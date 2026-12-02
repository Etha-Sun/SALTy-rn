(* Per-lane theorems for the three qu8 prelu kernels (vprelu, vpreluc, vrpreluc): AVX2 lane = RVV lane.
   The float chain (convert, multiply, clamp, magic bias, subtract, saturating narrow) is common; the three kernels
   differ only in how the accumulator and the scale are produced (chain_eq takes them as inputs). *)
From Coq Require Import ZArith List Lia Bool.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From PreluSpec Require Import FloatComm FloatLane ClampRel ClampRel2 AddMulRel AddRel PreluLane.
Local Open Scope Z_scope.

(* ---------------------------------------------------------------- common float chain *)
Definition rv_chain (Kz minb maxb accv scalev : Z) : Z :=
  let f := R.rv_fmul (R.rv_fcvt_f_x accv) scalev in
  let c := R.rv_fmin (R.rv_fmax f minb) maxb in
  rv_pack_u8 (R.rv_sub32 (R.rv_fadd c Mg) Kz).

Theorem chain_eq : forall zpo pmbX minb maxb accv scalev rmul radd,
  inr32 accv -> inr32 scalev -> inr32 minb -> inr32 maxb ->
  R.isnan32 minb = false -> R.isnan32 maxb = false ->
  X.ok_mul_ps (X.l_cvtepi32_ps accv) scalev rmul ->
  X.ok_add_ps (X.l_min_ps (X.l_max_ps rmul minb) maxb) Mg radd ->
  pmbX = 1262485504 - zpo ->
  x86_pack_u8 (X.l_sub_epi32 radd (X.u32 pmbX)) = rv_chain pmbX minb maxb accv scalev.
Proof.
  intros zpo Kz minb maxb accv scalev rmul radd Hacc Hsc Hmin Hmax Nmin Nmax Hmul Hadd _.
  rewrite (cvt_same _ Hacc) in Hmul.
  destruct (x86_mul_lane _ _ _ (bits_inr _) Hsc Hmul) as [Hr Hnv].
  set (f := R.rv_fmul (R.rv_fcvt_f_x accv) scalev).
  assert (Hf : inr32 f) by (subst f; unfold R.rv_fmul; apply bits_inr).
  assert (Hnv' : N.nan_eqv rmul f) by (subst f; exact Hnv).
  destruct (clamp_rel rmul f minb maxb Hr Hf Hmin Hmax Nmin Nmax Hnv') as [Hz [N1 [N2 [I1 I2]]]].
  assert (Hadd' : radd = R.rv_fadd (R.rv_fmin (R.rv_fmax f minb) maxb) Mg).
  { eapply x86_add_magic; [exact I1 | exact I2 | exact N1 | exact N2 | exact Hz | exact Hadd]. }
  unfold rv_chain. fold f. rewrite <- Hadd'.
  rewrite sub_same.
  pose proof (sub_inr radd Kz) as Hs.
  rewrite x86_pack_u8_eq by exact Hs.
  rewrite rv_pack_u8_eq by exact Hs.
  reflexivity.
Qed.

(* ---------------------------------------------------------------- integer front ends *)
Definition x_vas (zpa a : Z) : Z := X.l_sub_epi32 a (X.u32 zpa).
Definition x_cmp (zpa a : Z) : Z := X.l_cmpgt_epi32 0 (x_vas zpa a).

Lemma cmp_cases : forall zpa a,
  (R.rv_slt32 (R.rv_sub32 a zpa) 0 = 0 /\ x_cmp zpa a = 0) \/ (R.rv_slt32 (R.rv_sub32 a zpa) 0 = 1 /\ x_cmp zpa a = 4294967295).
Proof.
  intros zpa a. unfold x_cmp, x_vas. rewrite sub_same.
  unfold X.l_cmpgt_epi32, R.rv_slt32, R.b2z.
  pose proof (sub_inr a zpa) as Hin.
  rewrite (s32_same _ Hin).
  assert (E0 : X.s32 0 = 0) by reflexivity. rewrite E0.
  assert (E1 : R.s32 0 = 0) by reflexivity. rewrite E1.
  destruct (R.s32 (R.rv_sub32 a zpa) <? 0) eqn:E.
  - right. split; reflexivity.
  - left. split; reflexivity.
Qed.

(* vprelu and vpreluc: accumulator = a_sub < 0 ? a_sub * multiplier : a_sub ; scale = a_sub < 0 ? negative : positive *)
Definition x_accg (zpa vbl a : Z) : Z :=
  X.l_blendv_epi8 (x_vas zpa a) (X.l_mullo_epi32 (x_vas zpa a) vbl) (x_cmp zpa a).
Definition rv_accg (zpa vbz a : Z) : Z :=
  let vas := R.rv_sub32 a zpa in if R.rv_slt32 vas 0 =? 0 then vas else R.rv_mul32 vas vbz.
Definition x_scale (zpa a pmb nmb : Z) : Z := X.l_blendv_ps pmb nmb (x_cmp zpa a).
Definition rv_scale (zpa a pmb nmb : Z) : Z :=
  if R.rv_slt32 (R.rv_sub32 a zpa) 0 =? 0 then pmb else nmb.

Lemma accg_same : forall zpa vbl vbz a, 0 <= a < 256 -> inr32 vbl -> vbl = R.u32 vbz ->
  x_accg zpa vbl a = rv_accg zpa vbz a /\ inr32 (rv_accg zpa vbz a).
Proof.
  intros zpa vbl vbz a Ha Hv E. unfold x_accg, rv_accg, x_vas. rewrite !sub_same.
  assert (Hm : X.l_mullo_epi32 (R.rv_sub32 a zpa) vbl = R.rv_mul32 (R.rv_sub32 a zpa) vbz).
  { unfold X.l_mullo_epi32, R.rv_mul32, R.u32, X.M32. rewrite E. unfold R.u32.
    rewrite Zmult_mod_idemp_r. reflexivity. }
  rewrite Hm.
  pose proof (sub_inr a zpa) as I1. pose proof (mul_inr (R.rv_sub32 a zpa) vbz) as I2.
  destruct (cmp_cases zpa a) as [[M C] | [M C]].
  - rewrite M, C. simpl. rewrite blend_epi8_zero by assumption. split; [reflexivity | exact I1].
  - rewrite M, C. simpl. rewrite blend_epi8_ones by assumption. split; [reflexivity | exact I2].
Qed.

Lemma scale_same : forall zpa a pmb nmb, x_scale zpa a pmb nmb = rv_scale zpa a pmb nmb.
Proof.
  intros zpa a pmb nmb. unfold x_scale, rv_scale.
  destruct (cmp_cases zpa a) as [[M C] | [M C]].
  - rewrite M, C. destruct (blend_ps_cases pmb nmb) as [B0 _]. exact B0.
  - rewrite M, C. destruct (blend_ps_cases pmb nmb) as [_ B1]. exact B1.
Qed.

(* the vector multiplier of qu8-vprelu: lane = b - slope_zero_point *)
Definition x_vb (zpb b : Z) : Z := X.l_sub_epi32 b (X.u32 zpb).
Definition rv_vb (zpb b : Z) : Z := R.rv_sub32 b zpb.

Definition rv_lane_vprelu (zpa zpb Kz pmb nmb minb maxb a b : Z) : Z :=
  rv_chain Kz minb maxb (rv_accg zpa (rv_vb zpb b) a) (rv_scale zpa a pmb nmb).

Theorem lane_vprelu : forall zpa zpb zpo pmb nmb minb maxb a b rmul radd,
  0 <= a < 256 -> 0 <= b < 256 ->
  inr32 pmb -> inr32 nmb -> inr32 minb -> inr32 maxb ->
  R.isnan32 minb = false -> R.isnan32 maxb = false ->
  X.ok_mul_ps (X.l_cvtepi32_ps (x_accg zpa (x_vb zpb b) a)) (x_scale zpa a pmb nmb) rmul ->
  X.ok_add_ps (X.l_min_ps (X.l_max_ps rmul minb) maxb) Mg radd ->
  x86_pack_u8 (X.l_sub_epi32 radd (X.u32 (1262485504 - zpo))) =
  rv_lane_vprelu zpa zpb (1262485504 - zpo) pmb nmb minb maxb a b.
Proof.
  intros zpa zpb zpo pmb nmb minb maxb a b rmul radd Ha Hb Hpm Hnm Hmin Hmax Nmin Nmax Hmul Hadd.
  assert (Hvb : x_vb zpb b = rv_vb zpb b) by (unfold x_vb, rv_vb; apply sub_same).
  assert (Hvbi : inr32 (rv_vb zpb b)) by (unfold rv_vb; apply sub_inr).
  assert (Hvu : x_vb zpb b = R.u32 (rv_vb zpb b)).
  { rewrite Hvb. unfold R.u32. destruct Hvbi as [H1 H2]. rewrite Z.mod_small by lia. reflexivity. }
  destruct (accg_same zpa (x_vb zpb b) (rv_vb zpb b) a Ha (ltac:(rewrite Hvb; exact Hvbi)) Hvu) as [Hacc Hacc_in].
  rewrite Hacc in Hmul. rewrite scale_same in Hmul.
  assert (Hsc : inr32 (rv_scale zpa a pmb nmb)) by (unfold rv_scale; destruct (R.rv_slt32 (R.rv_sub32 a zpa) 0 =? 0); assumption).
  unfold rv_lane_vprelu.
  eapply (chain_eq zpo _ minb maxb _ _ rmul radd Hacc_in Hsc Hmin Hmax Nmin Nmax Hmul Hadd eq_refl).
Qed.

(* vpreluc: the multiplier is the scalar  slope = b0 - slope_zero_point  (a C int), broadcast by _mm256_set1_epi32 *)
Definition rv_lane_vpreluc (zpa sl Kz pmb nmb minb maxb a : Z) : Z :=
  rv_chain Kz minb maxb (rv_accg zpa sl a) (rv_scale zpa a pmb nmb).

Theorem lane_vpreluc : forall zpa sl zpo pmb nmb minb maxb a rmul radd,
  0 <= a < 256 ->
  inr32 pmb -> inr32 nmb -> inr32 minb -> inr32 maxb ->
  R.isnan32 minb = false -> R.isnan32 maxb = false ->
  X.ok_mul_ps (X.l_cvtepi32_ps (x_accg zpa (X.u32 sl) a)) (x_scale zpa a pmb nmb) rmul ->
  X.ok_add_ps (X.l_min_ps (X.l_max_ps rmul minb) maxb) Mg radd ->
  x86_pack_u8 (X.l_sub_epi32 radd (X.u32 (1262485504 - zpo))) =
  rv_lane_vpreluc zpa sl (1262485504 - zpo) pmb nmb minb maxb a.
Proof.
  intros zpa sl zpo pmb nmb minb maxb a rmul radd Ha Hpm Hnm Hmin Hmax Nmin Nmax Hmul Hadd.
  assert (Hui : inr32 (X.u32 sl)) by (unfold inr32, X.u32, X.M32; apply Z.mod_pos_bound; lia).
  assert (Hvu : X.u32 sl = R.u32 sl) by reflexivity.
  destruct (accg_same zpa (X.u32 sl) sl a Ha Hui Hvu) as [Hacc Hacc_in].
  rewrite Hacc in Hmul. rewrite scale_same in Hmul.
  assert (Hsc : inr32 (rv_scale zpa a pmb nmb)) by (unfold rv_scale; destruct (R.rv_slt32 (R.rv_sub32 a zpa) 0 =? 0); assumption).
  unfold rv_lane_vpreluc.
  eapply (chain_eq zpo _ minb maxb _ _ rmul radd Hacc_in Hsc Hmin Hmax Nmin Nmax Hmul Hadd eq_refl).
Qed.

(* vrpreluc: compare and select on the broadcast slope itself *)
Definition x_cmps (sl : Z) : Z := X.l_cmpgt_epi32 0 (X.u32 sl).

Definition x_accr (zpa sl a : Z) : Z :=
  X.l_blendv_epi8 (X.u32 sl) (X.l_mullo_epi32 (x_vas zpa a) (X.u32 sl)) (x_cmps sl).
Definition rv_accr (zpa sl a : Z) : Z :=
  let vslope := R.u32 sl in
  if R.rv_slt32 vslope 0 =? 0 then vslope else R.rv_mul32 (R.rv_sub32 a zpa) sl.
Definition x_scaler (sl rpm nmb : Z) : Z := X.l_blendv_ps rpm nmb (x_cmps sl).
Definition rv_scaler (sl rpm nmb : Z) : Z := if R.rv_slt32 (R.u32 sl) 0 =? 0 then rpm else nmb.

Lemma cmps_cases : forall sl,
  (R.rv_slt32 (R.u32 sl) 0 = 0 /\ x_cmps sl = 0) \/ (R.rv_slt32 (R.u32 sl) 0 = 1 /\ x_cmps sl = 4294967295).
Proof.
  intros sl. unfold x_cmps, X.l_cmpgt_epi32, R.rv_slt32, R.b2z.
  assert (Hin : inr32 (R.u32 sl)) by (unfold inr32, R.u32; apply Z.mod_pos_bound; lia).
  assert (Hu : X.u32 sl = R.u32 sl) by reflexivity. rewrite Hu.
  rewrite (s32_same _ Hin).
  assert (E0 : X.s32 0 = 0) by reflexivity. rewrite E0.
  assert (E1 : R.s32 0 = 0) by reflexivity. rewrite E1.
  destruct (R.s32 (R.u32 sl) <? 0) eqn:E.
  - right. split; reflexivity.
  - left. split; reflexivity.
Qed.

Lemma accr_same : forall zpa sl a, 0 <= a < 256 ->
  x_accr zpa sl a = rv_accr zpa sl a /\ inr32 (rv_accr zpa sl a).
Proof.
  intros zpa sl a Ha. unfold x_accr, rv_accr, x_vas. rewrite sub_same.
  assert (Hui : inr32 (R.u32 sl)) by (unfold inr32, R.u32; apply Z.mod_pos_bound; lia).
  assert (Hu : X.u32 sl = R.u32 sl) by reflexivity.
  assert (Hm : X.l_mullo_epi32 (R.rv_sub32 a zpa) (X.u32 sl) = R.rv_mul32 (R.rv_sub32 a zpa) sl).
  { unfold X.l_mullo_epi32, R.rv_mul32, R.u32, X.M32, X.u32. rewrite Zmult_mod_idemp_r. reflexivity. }
  rewrite Hm, Hu.
  pose proof (mul_inr (R.rv_sub32 a zpa) sl) as I2.
  destruct (cmps_cases sl) as [[M C] | [M C]].
  - rewrite M, C. simpl. rewrite blend_epi8_zero by (first [assumption | apply mul_inr]). split; [reflexivity | exact Hui].
  - rewrite M, C. simpl. rewrite blend_epi8_ones by (first [assumption | apply mul_inr]). split; [reflexivity | exact I2].
Qed.

Lemma scaler_same : forall sl rpm nmb, x_scaler sl rpm nmb = rv_scaler sl rpm nmb.
Proof.
  intros sl rpm nmb. unfold x_scaler, rv_scaler.
  destruct (cmps_cases sl) as [[M C] | [M C]].
  - rewrite M, C. destruct (blend_ps_cases rpm nmb) as [B0 _]. exact B0.
  - rewrite M, C. destruct (blend_ps_cases rpm nmb) as [_ B1]. exact B1.
Qed.

Definition rv_lane_vrpreluc (zpa sl Kz rpm nmb minb maxb a : Z) : Z :=
  rv_chain Kz minb maxb (rv_accr zpa sl a) (rv_scaler sl rpm nmb).

Theorem lane_vrpreluc : forall zpa sl zpo rpm nmb minb maxb a rmul radd,
  0 <= a < 256 ->
  inr32 rpm -> inr32 nmb -> inr32 minb -> inr32 maxb ->
  R.isnan32 minb = false -> R.isnan32 maxb = false ->
  X.ok_mul_ps (X.l_cvtepi32_ps (x_accr zpa sl a)) (x_scaler sl rpm nmb) rmul ->
  X.ok_add_ps (X.l_min_ps (X.l_max_ps rmul minb) maxb) Mg radd ->
  x86_pack_u8 (X.l_sub_epi32 radd (X.u32 (1262485504 - zpo))) =
  rv_lane_vrpreluc zpa sl (1262485504 - zpo) rpm nmb minb maxb a.
Proof.
  intros zpa sl zpo rpm nmb minb maxb a rmul radd Ha Hrp Hnm Hmin Hmax Nmin Nmax Hmul Hadd.
  destruct (accr_same zpa sl a Ha) as [Hacc Hacc_in].
  rewrite Hacc in Hmul. rewrite scaler_same in Hmul.
  assert (Hsc : inr32 (rv_scaler sl rpm nmb)) by (unfold rv_scaler; destruct (R.rv_slt32 (R.u32 sl) 0 =? 0); assumption).
  unfold rv_lane_vrpreluc.
  eapply (chain_eq zpo _ minb maxb _ _ rmul radd Hacc_in Hsc Hmin Hmax Nmin Nmax Hmul Hadd eq_refl).
Qed.

Print Assumptions lane_vprelu.
Print Assumptions lane_vpreluc.
Print Assumptions lane_vrpreluc.
