From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From PreluSpec Require Import PreluCore PreluSpec PreluChain.
From RvvContracts Require Import RvvLanes.
From X86Contracts Require Import X86Lanes X86Lists.
Import ListNotations.
Local Open Scope Z_scope.

Lemma p32 : 2 ^ 32 = 4294967296. Proof. reflexivity. Qed.
Lemma p31 : 2 ^ 31 = 2147483648. Proof. reflexivity. Qed.

Lemma wrap32_range : forall z, -2147483648 <= wrap32 z <= 2147483647.
Proof.
  intro z. unfold wrap32. pose proof (Z.mod_pos_bound (z + 2 ^ 31) (2 ^ 32) ltac:(lia)). rewrite p32, p31 in *. lia.
Qed.

Lemma wrap32_small : forall z, -2147483648 <= z <= 2147483647 -> wrap32 z = z.
Proof.
  intros z H. unfold wrap32. rewrite Z.mod_small by (rewrite p31, p32; lia). rewrite p31. lia.
Qed.

Lemma wrap32_idem : forall x, wrap32 (wrap32 x) = wrap32 x.
Proof. intro x. apply wrap32_small, wrap32_range. Qed.

Lemma wrap32_unfold : forall z, wrap32 z = (z + 2147483648) mod 4294967296 - 2147483648.
Proof. intro z. unfold wrap32. rewrite p31, p32. reflexivity. Qed.

Lemma wrap32_ex : forall z, exists q, wrap32 z = z - 4294967296 * q.
Proof.
  intro z. exists ((z + 2147483648) / 4294967296). rewrite wrap32_unfold.
  rewrite (Z.mod_eq (z + 2147483648) 4294967296) by lia. lia.
Qed.

Lemma wrap32_congr : forall a b k, a = b + 4294967296 * k -> wrap32 a = wrap32 b.
Proof.
  intros a b k H. rewrite !wrap32_unfold. subst a.
  replace (b + 4294967296 * k + 2147483648) with ((b + 2147483648) + k * 4294967296) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma xs_xu : forall z, xs (xu z) = wrap32 z.
Proof.
  intro z. unfold xs, xu. apply wrap32_congr with (k := - (z / 4294967296)).
  rewrite (Z.mod_eq z 4294967296) by lia. lia.
Qed.

Lemma xu_range : forall z, 0 <= xu z < 4294967296.
Proof. intro z. unfold xu. apply Z.mod_pos_bound. lia. Qed.

Lemma xs_range : forall z, -2147483648 <= xs z <= 2147483647.
Proof. intro z. apply wrap32_range. Qed.

Lemma xu_xs : forall z, xu (xs z) = z mod 4294967296.
Proof.
  intro z. unfold xu, xs. destruct (wrap32_ex z) as [q H]. rewrite H.
  replace (z - 4294967296 * q) with (z + (- q) * 4294967296) by lia. apply Z.mod_add. lia.
Qed.

Lemma wrap32_sub_wrap_r : forall a b, wrap32 (a - wrap32 b) = wrap32 (a - b).
Proof.
  intros a b. destruct (wrap32_ex b) as [q H]. apply wrap32_congr with (k := q). rewrite H. lia.
Qed.

Lemma wrap32_mul_wrap_l : forall a b, wrap32 (wrap32 a * b) = wrap32 (a * b).
Proof.
  intros a b. destruct (wrap32_ex a) as [q H]. apply wrap32_congr with (k := - (q * b)). rewrite H. ring.
Qed.

(* ---- lane lemmas: the signed value xs of a lane of the result list ---- *)
Lemma xs_amap1 : forall f n X j, 0 <= j < n -> xs (Znth j (amap1 f n X) 0) = wrap32 (f (xs (Znth j X 0))).
Proof. intros. unfold amap1. rewrite Znth_agen by lia. apply xs_xu. Qed.
Lemma xs_amap2 : forall f n X Y j, 0 <= j < n -> xs (Znth j (amap2 f n X Y) 0) = wrap32 (f (xs (Znth j X 0)) (xs (Znth j Y 0))).
Proof. intros. unfold amap2. rewrite Znth_agen by lia. apply xs_xu. Qed.
Lemma xs_amap3 : forall f n X Y M j, 0 <= j < n ->
  xs (Znth j (amap3 f n X Y M) 0) = wrap32 (f (xs (Znth j X 0)) (xs (Znth j Y 0)) (xs (Znth j M 0))).
Proof. intros. unfold amap3. rewrite Znth_agen by lia. apply xs_xu. Qed.

Lemma xs_sub : forall X Y j, 0 <= j < 8 ->
  xs (Znth j (x86_sub_epi32_list X Y) 0) = wrap32 (xs (Znth j X 0) - xs (Znth j Y 0)).
Proof. intros. unfold x86_sub_epi32_list. rewrite xs_amap2 by lia. unfold x86_sub_epi32. apply wrap32_idem. Qed.
Lemma xs_mullo : forall X Y j, 0 <= j < 8 ->
  xs (Znth j (x86_mullo_epi32_list X Y) 0) = wrap32 (xs (Znth j X 0) * xs (Znth j Y 0)).
Proof. intros. unfold x86_mullo_epi32_list. rewrite xs_amap2 by lia. unfold x86_mullo_epi32. apply wrap32_idem. Qed.
Lemma xs_cmpgt : forall X Y j, 0 <= j < 8 ->
  xs (Znth j (x86_cmpgt_epi32_list X Y) 0) = if xs (Znth j Y 0) <? xs (Znth j X 0) then -1 else 0.
Proof.
  intros. unfold x86_cmpgt_epi32_list. rewrite xs_amap2 by lia. unfold x86_cmpgt_epi32.
  apply wrap32_small. destruct (_ <? _); lia.
Qed.

Lemma blendv_m1 : forall a b, x86_blendv_epi8 a b (-1) = b.
Proof.
  intros a b. unfold x86_blendv_epi8. cbv [Z.testbit]. cbn.
  replace (wrap32 4294967295) with (-1) by reflexivity.
  change (Z.lnot (-1)) with 0. rewrite Z.land_0_r, Z.lor_0_l. apply Z.land_m1_r.
Qed.
Lemma blendv_0 : forall a b, x86_blendv_epi8 a b 0 = a.
Proof.
  intros a b. unfold x86_blendv_epi8. cbv [Z.testbit]. cbn.
  replace (wrap32 0) with 0 by reflexivity.
  change (Z.lnot 0) with (-1). rewrite Z.land_0_r, Z.lor_0_r. apply Z.land_m1_r.
Qed.

(* ---- float lanes ---- *)
Definition fl (L : list Z) (j : Z) : fp32 := x86_f_of_lane (xs (Znth j L 0)).

Lemma x86_f_of_lane_of_f : forall x, x86_f_of_lane (x86_lane_of_f x) = x.
Proof. intro x. exact (f_of_lane_of_f x). Qed.

Lemma lane_of_f_wrap : forall x, wrap32 (x86_lane_of_f x) = x86_lane_of_f x.
Proof. intro x. unfold x86_lane_of_f. apply wrap32_idem. Qed.

Lemma fl_amap2 : forall (g : fp32 -> fp32 -> fp32) X Y j, 0 <= j < 8 ->
  fl (amap2 (fun a b => x86_lane_of_f (g (x86_f_of_lane a) (x86_f_of_lane b))) 8 X Y) j = g (fl X j) (fl Y j).
Proof.
  intros g X Y j Hj. unfold fl. rewrite xs_amap2 by lia. rewrite lane_of_f_wrap. apply x86_f_of_lane_of_f.
Qed.

Lemma fl_mul : forall X Y j, 0 <= j < 8 -> fl (x86_mul_ps_list X Y) j = fp32_mul (fl X j) (fl Y j).
Proof. intros. apply (fl_amap2 fp32_mul); lia. Qed.
Lemma fl_add : forall X Y j, 0 <= j < 8 -> fl (x86_add_ps_list X Y) j = fp32_add (fl X j) (fl Y j).
Proof. intros. apply (fl_amap2 fp32_add); lia. Qed.
Lemma fl_min : forall X Y j, 0 <= j < 8 -> fl (x86_min_ps_list X Y) j = x86_min (fl X j) (fl Y j).
Proof. intros. apply (fl_amap2 x86_min); lia. Qed.
Lemma fl_max : forall X Y j, 0 <= j < 8 -> fl (x86_max_ps_list X Y) j = x86_max (fl X j) (fl Y j).
Proof. intros. apply (fl_amap2 x86_max); lia. Qed.

Lemma fl_cvt : forall X j, 0 <= j < 8 -> fl (x86_cvtepi32_ps_list X) j = fp32_of_Z (xs (Znth j X 0)).
Proof.
  intros. unfold fl, x86_cvtepi32_ps_list. rewrite xs_amap1 by lia. unfold x86_cvtepi32_ps.
  rewrite lane_of_f_wrap. apply x86_f_of_lane_of_f.
Qed.

Lemma xs_set1_epi32 : forall v j, 0 <= j < 8 -> xs (Znth j (x86_set1_epi32_list v) 0) = wrap32 v.
Proof. intros. unfold x86_set1_epi32_list. rewrite Znth_agen by lia. apply xs_xu. Qed.

Lemma fl_set1 : forall x j, 0 <= j < 8 -> fl (x86_set1_ps_list x) j = x.
Proof.
  intros. unfold fl, x86_set1_ps_list. rewrite Znth_agen by lia. rewrite xs_xu.
  unfold x86_set1_ps. rewrite lane_of_f_wrap. apply x86_f_of_lane_of_f.
Qed.

Lemma xs_setzero : forall j, 0 <= j < 8 -> xs (Znth j x86_setzero_list 0) = 0.
Proof. intros. unfold x86_setzero_list. rewrite Znth_agen by lia. reflexivity. Qed.

Lemma Znth_cast256 : forall X j, 0 <= j < 8 -> Znth j (x86_cast256_list X) 0 = Znth j X 0.
Proof. intros. unfold x86_cast256_list. rewrite Znth_agen by lia. reflexivity. Qed.

Lemma fl_blendv : forall X Y M j, 0 <= j < 8 ->
  fl (x86_blendv_ps_list X Y M) j = if xs (Znth j M 0) <? 0 then fl Y j else fl X j.
Proof.
  intros. unfold fl, x86_blendv_ps_list. rewrite xs_amap3 by lia. unfold x86_blendv_ps.
  destruct (xs (Znth j M 0) <? 0); rewrite wrap32_small by apply xs_range; reflexivity.
Qed.

Lemma xs_blendv_epi8_cmp : forall X Y M j, 0 <= j < 8 ->
  xs (Znth j M 0) = -1 \/ xs (Znth j M 0) = 0 ->
  xs (Znth j (x86_blendv_epi8_list X Y M) 0) = if xs (Znth j M 0) =? 0 then xs (Znth j X 0) else xs (Znth j Y 0).
Proof.
  intros X Y M j Hj [H | H]; unfold x86_blendv_epi8_list; rewrite xs_amap3 by lia; rewrite H.
  - rewrite blendv_m1. cbn. apply wrap32_small, xs_range.
  - rewrite blendv_0. cbn. apply wrap32_small, xs_range.
Qed.

Lemma int8_Znth : forall l i, Forall (fun x => -128 <= x <= 127) l -> 0 <= i < Zlength l -> -128 <= Znth i l 0 <= 127.
Proof.
  intros l i H Hi. unfold Znth. rewrite Zlength_correct in Hi.
  eapply Forall_nth with (i := Z.to_nat i) (d := 0) in H; [exact H | lia].
Qed.

(* ---- bytes ---- *)
Lemma wrap8_range : forall z, -128 <= wrap8 z <= 127.
Proof. intro z. unfold wrap8. pose proof (Z.mod_pos_bound (z + 128) 256 ltac:(lia)). lia. Qed.

Lemma wrap8_add256 : forall z m, wrap8 (z + 256 * m) = wrap8 z.
Proof.
  intros z m. unfold wrap8.
  replace (z + 256 * m + 128) with ((z + 128) + m * 256) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma wrap8_mod256 : forall b, -128 <= b <= 127 -> wrap8 (b mod 256) = b.
Proof.
  intros b H. unfold wrap8. rewrite Zplus_mod_idemp_l.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma wrap32_as : forall N, wrap32 N = N - 4294967296 * ((N + 2147483648) / 4294967296).
Proof.
  intro N. rewrite wrap32_unfold.
  rewrite (Z.mod_eq (N + 2147483648) 4294967296) by lia. lia.
Qed.

Lemma byte_le32 : forall b0 b1 b2 b3,
  -128 <= b0 <= 127 -> -128 <= b1 <= 127 -> -128 <= b2 <= 127 -> -128 <= b3 <= 127 ->
  x86_byte (x86_le32 b0 b1 b2 b3) 0 = b0 /\ x86_byte (x86_le32 b0 b1 b2 b3) 1 = b1 /\
  x86_byte (x86_le32 b0 b1 b2 b3) 2 = b2 /\ x86_byte (x86_le32 b0 b1 b2 b3) 3 = b3.
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3.
  assert (R0 := Z.mod_pos_bound b0 256 ltac:(lia)). assert (R1 := Z.mod_pos_bound b1 256 ltac:(lia)).
  assert (R2 := Z.mod_pos_bound b2 256 ltac:(lia)). assert (R3 := Z.mod_pos_bound b3 256 ltac:(lia)).
  set (u0 := b0 mod 256) in *. set (u1 := b1 mod 256) in *. set (u2 := b2 mod 256) in *. set (u3 := b3 mod 256) in *.
  assert (E0 : wrap8 u0 = b0) by (apply wrap8_mod256; lia). assert (E1 : wrap8 u1 = b1) by (apply wrap8_mod256; lia).
  assert (E2 : wrap8 u2 = b2) by (apply wrap8_mod256; lia). assert (E3 : wrap8 u3 = b3) by (apply wrap8_mod256; lia).
  unfold x86_le32. fold u0 u1 u2 u3.
  rewrite (wrap32_as (u0 + 256 * u1 + 65536 * u2 + 16777216 * u3)).
  set (c := (u0 + 256 * u1 + 65536 * u2 + 16777216 * u3 + 2147483648) / 4294967296).
  unfold x86_byte. rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ (8 * 0)) with 1; change (2 ^ (8 * 1)) with 256;
  change (2 ^ (8 * 2)) with 65536; change (2 ^ (8 * 3)) with 16777216.
  rewrite Z.div_1_r.
  repeat split.
  - replace (u0 + 256 * u1 + 65536 * u2 + 16777216 * u3 - 4294967296 * c)
      with (u0 + 256 * (u1 + 256 * u2 + 65536 * u3 - 16777216 * c)) by lia.
    rewrite wrap8_add256. exact E0.
  - assert (F : (u0 + 256 * u1 + 65536 * u2 + 16777216 * u3 - 4294967296 * c) / 256
                = u1 + 256 * (u2 + 256 * u3 - 65536 * c)).
    { symmetry. apply Zdiv_unique with u0; lia. }
    rewrite F, wrap8_add256. exact E1.
  - assert (F : (u0 + 256 * u1 + 65536 * u2 + 16777216 * u3 - 4294967296 * c) / 65536
                = u2 + 256 * (u3 - 256 * c)).
    { symmetry. apply Zdiv_unique with (u0 + 256 * u1); lia. }
    rewrite F, wrap8_add256. exact E2.
  - assert (F : (u0 + 256 * u1 + 65536 * u2 + 16777216 * u3 - 4294967296 * c) / 16777216
                = u3 + 256 * (- c)).
    { symmetry. apply Zdiv_unique with (u0 + 256 * u1 + 65536 * u2); lia. }
    rewrite F, wrap8_add256. exact E3.
Qed.

Lemma xs_le32 : forall b0 b1 b2 b3, xs (xu (x86_le32 b0 b1 b2 b3)) = x86_le32 b0 b1 b2 b3.
Proof. intros. rewrite xs_xu. unfold x86_le32. apply wrap32_idem. Qed.

(* ---- loads: lane j of cvtepi8(loadu(A)) is the signed byte A[j], for j < 8 ---- *)
Lemma xs_cvt_load_gen : forall (ld : list Z -> list Z) A j,
  0 <= j < 8 -> Forall (fun x => -128 <= x <= 127) A -> 8 <= Zlength A ->
  (forall q, 0 <= q < 2 -> Znth q (ld A) 0 = xu (x86_le32 (Znth (4 * q) A 0) (Znth (4 * q + 1) A 0) (Znth (4 * q + 2) A 0) (Znth (4 * q + 3) A 0))) ->
  xs (Znth j (x86_cvtepi8_epi32_list (ld A)) 0) = Znth j A 0.
Proof.
  intros ld A j Hj HA HL Hld. unfold x86_cvtepi8_epi32_list. rewrite Znth_agen by lia. rewrite xs_xu.
  unfold x86_cvtepi8_epi32.
  assert (Hq : 0 <= j / 4 < 2) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  rewrite (Hld (j / 4) Hq), xs_le32.
  assert (Hj4 : j = 4 * (j / 4) + j mod 4) by (apply Z.div_mod; lia).
  assert (Hm : 0 <= j mod 4 < 4) by (apply Z.mod_pos_bound; lia).
  assert (I0 := int8_Znth A (4 * (j / 4)) HA ltac:(lia)).
  assert (I1 := int8_Znth A (4 * (j / 4) + 1) HA ltac:(lia)).
  assert (I2 := int8_Znth A (4 * (j / 4) + 2) HA ltac:(lia)).
  assert (I3 := int8_Znth A (4 * (j / 4) + 3) HA ltac:(lia)).
  destruct (byte_le32 _ _ _ _ I0 I1 I2 I3) as [E0 [E1 [E2 E3]]].
  assert (Hc : j mod 4 = 0 \/ j mod 4 = 1 \/ j mod 4 = 2 \/ j mod 4 = 3) by lia.
  destruct Hc as [Hc | [Hc | [Hc | Hc]]]; rewrite Hc.
  - rewrite E0. rewrite wrap32_small by lia. f_equal. lia.
  - rewrite E1. rewrite wrap32_small by lia. f_equal. lia.
  - rewrite E2. rewrite wrap32_small by lia. f_equal. lia.
  - rewrite E3. rewrite wrap32_small by lia. f_equal. lia.
Qed.

Lemma xs_cvt_load64 : forall A j, 0 <= j < 8 -> Forall (fun x => -128 <= x <= 127) A -> 8 <= Zlength A ->
  xs (Znth j (x86_cvtepi8_epi32_list (x86_loadu_si64_list A)) 0) = Znth j A 0.
Proof.
  intros A j Hj HA HL. apply xs_cvt_load_gen; auto.
  intros q Hq. unfold x86_loadu_si64_list. rewrite Znth_agen by lia.
  destruct (q <? 2) eqn:E; [reflexivity | apply Z.ltb_ge in E; lia].
Qed.

Lemma xs_cvt_load128 : forall A j, 0 <= j < 8 -> Forall (fun x => -128 <= x <= 127) A -> 8 <= Zlength A ->
  xs (Znth j (x86_cvtepi8_epi32_list (x86_loadu_si128_list A)) 0) = Znth j A 0.
Proof.
  intros A j Hj HA HL. apply xs_cvt_load_gen; auto.
  intros q Hq. unfold x86_loadu_si128_list. rewrite Znth_agen by lia. reflexivity.
Qed.

(* ---- the per-lane chain of the AVX2 kernel ---- *)
Definition x_pipe (zpa zpb zpo : Z) (pm nm lo hi mg : fp32) (VA VB : list Z) : list Z :=
  let sa := x86_sub_epi32_list VA (x86_set1_epi32_list zpa) in
  let sb := x86_sub_epi32_list VB (x86_set1_epi32_list zpb) in
  let cmp := x86_cmpgt_epi32_list x86_setzero_list sa in
  let acc := x86_blendv_epi8_list sa (x86_mullo_epi32_list sa sb) cmp in
  let sc := x86_blendv_ps_list (x86_set1_ps_list pm) (x86_set1_ps_list nm) (x86_cast256_list cmp) in
  let fp := x86_mul_ps_list (x86_cvtepi32_ps_list acc) sc in
  let bi := x86_add_ps_list (x86_min_ps_list (x86_max_ps_list fp (x86_set1_ps_list lo)) (x86_set1_ps_list hi))
                            (x86_set1_ps_list mg) in
  x86_sub_epi32_list (x86_cast256_list bi) (x86_set1_epi32_list (1262485504 - zpo)).

Lemma xs_add : forall X Y j, 0 <= j < 8 ->
  xs (Znth j (x86_add_ps_list X Y) 0) = x86_lane_of_f (fp32_add (fl X j) (fl Y j)).
Proof.
  intros. unfold x86_add_ps_list. rewrite xs_amap2 by lia. unfold x86_add_ps. apply lane_of_f_wrap.
Qed.

Lemma pipe_lane : forall zpa zpb zpo pm nm mn mx VA VB a b j, 0 <= j < 8 ->
  xs (Znth j VA 0) = a -> xs (Znth j VB 0) = b ->
  sat8 (sat16 (xs (Znth j (x_pipe zpa zpb zpo pm nm (fp32_of_Z (mn - zpo)) (fp32_of_Z (mx - zpo)) magic VA VB) 0)))
  = prelu_core x86_max x86_min zpa zpb zpo pm nm mn mx a b.
Proof.
  intros zpa zpb zpo pm nm mn mx VA VB a b j Hj HA HB. unfold x_pipe. cbv zeta.
  assert (Hsa : xs (Znth j (x86_sub_epi32_list VA (x86_set1_epi32_list zpa)) 0) = wrap32 (a - zpa))
    by (rewrite xs_sub by lia; rewrite xs_set1_epi32 by lia; rewrite HA; apply wrap32_sub_wrap_r).
  assert (Hsb : xs (Znth j (x86_sub_epi32_list VB (x86_set1_epi32_list zpb)) 0) = wrap32 (b - zpb))
    by (rewrite xs_sub by lia; rewrite xs_set1_epi32 by lia; rewrite HB; apply wrap32_sub_wrap_r).
  set (SA := x86_sub_epi32_list VA (x86_set1_epi32_list zpa)) in *.
  set (SB := x86_sub_epi32_list VB (x86_set1_epi32_list zpb)) in *.
  assert (Hcmp : xs (Znth j (x86_cmpgt_epi32_list x86_setzero_list SA) 0) = if wrap32 (a - zpa) <? 0 then -1 else 0)
    by (rewrite xs_cmpgt by lia; rewrite Hsa, xs_setzero by lia; reflexivity).
  set (CMP := x86_cmpgt_epi32_list x86_setzero_list SA) in *.
  assert (Hcmp' : xs (Znth j CMP 0) = -1 \/ xs (Znth j CMP 0) = 0)
    by (rewrite Hcmp; destruct (wrap32 (a - zpa) <? 0); [left | right]; reflexivity).
  assert (Hacc : xs (Znth j (x86_blendv_epi8_list SA (x86_mullo_epi32_list SA SB) CMP) 0)
                 = if wrap32 (a - zpa) <? 0 then wrap32 (wrap32 (a - zpa) * wrap32 (b - zpb)) else wrap32 (a - zpa)).
  { rewrite (xs_blendv_epi8_cmp SA (x86_mullo_epi32_list SA SB) CMP j Hj Hcmp'). rewrite Hcmp.
    destruct (wrap32 (a - zpa) <? 0); [change (-1 =? 0) with false | change (0 =? 0) with true]; cbv iota; [rewrite xs_mullo, Hsa, Hsb by lia; reflexivity | exact Hsa]. }
  assert (Hsc : fl (x86_blendv_ps_list (x86_set1_ps_list pm) (x86_set1_ps_list nm) (x86_cast256_list CMP)) j
                = if wrap32 (a - zpa) <? 0 then nm else pm).
  { rewrite fl_blendv by lia. rewrite Znth_cast256 by lia. rewrite Hcmp, !fl_set1 by lia.
    destruct (wrap32 (a - zpa) <? 0); reflexivity. }
  rewrite xs_sub by lia. rewrite Znth_cast256 by lia. rewrite xs_set1_epi32 by lia. rewrite xs_add by lia.
  rewrite fl_min, fl_max, fl_mul, fl_cvt by lia. rewrite !fl_set1 by lia. rewrite Hacc, Hsc.
  unfold x86_lane_of_f. rewrite wrap32_sub_wrap_r, wrap32_wrap32.
  unfold prelu_core. cbv zeta. reflexivity.
Qed.

(* ---- halves and packs ---- *)
Lemma wrap16_add65536 : forall z m, wrap16 (z + 65536 * m) = wrap16 z.
Proof.
  intros z m. unfold wrap16.
  replace (z + 65536 * m + 32768) with ((z + 32768) + m * 65536) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma wrap16_mod : forall b, -32768 <= b <= 32767 -> wrap16 (b mod 65536) = b.
Proof.
  intros b H. unfold wrap16. rewrite Zplus_mod_idemp_l.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma half_h2w : forall s0 s1, -32768 <= s0 <= 32767 -> -32768 <= s1 <= 32767 ->
  x86_half (x86_h2w s0 s1) 0 = s0 /\ x86_half (x86_h2w s0 s1) 1 = s1.
Proof.
  intros s0 s1 H0 H1.
  assert (R0 := Z.mod_pos_bound s0 65536 ltac:(lia)). assert (R1 := Z.mod_pos_bound s1 65536 ltac:(lia)).
  set (u0 := s0 mod 65536) in *. set (u1 := s1 mod 65536) in *.
  assert (E0 : wrap16 u0 = s0) by (apply wrap16_mod; lia). assert (E1 : wrap16 u1 = s1) by (apply wrap16_mod; lia).
  unfold x86_h2w. fold u0 u1.
  rewrite (wrap32_as (u0 + 65536 * u1)).
  set (c := (u0 + 65536 * u1 + 2147483648) / 4294967296).
  unfold x86_half. rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ (16 * 0)) with 1; change (2 ^ (16 * 1)) with 65536.
  rewrite Z.div_1_r.
  split.
  - replace (u0 + 65536 * u1 - 4294967296 * c) with (u0 + 65536 * (u1 - 65536 * c)) by lia.
    rewrite wrap16_add65536. exact E0.
  - assert (F : (u0 + 65536 * u1 - 4294967296 * c) / 65536 = u1 + 65536 * (- c)).
    { symmetry. apply Zdiv_unique with u0; lia. }
    rewrite F, wrap16_add65536. exact E1.
Qed.

Lemma sat16_range : forall z, -32768 <= sat16 z <= 32767.
Proof. intro z. unfold sat16, clampZ. lia. Qed.
Lemma sat8_range : forall z, -128 <= sat8 z <= 127.
Proof. intro z. unfold sat8, clampZ. lia. Qed.

Lemma sat8_sat16_of_half : forall s, -32768 <= s <= 32767 -> sat8 s = sat8 s. Proof. reflexivity. Qed.

Definition rlane (V : list Z) (i : Z) : Z := sat8 (sat16 (xs (Znth i V 0))).

Definition x_pack (V : list Z) : list Z :=
  x86_packs_epi32_list (x86_castsi256_si128_list V) (x86_extracti128_list V 1).

Lemma xs_pack_word : forall V j, 0 <= j < 4 ->
  xs (Znth j (x_pack V) 0) = x86_packs_epi32 (xs (Znth (2 * j) V 0)) (xs (Znth (2 * j + 1) V 0)).
Proof.
  intros V j Hj. unfold x_pack, x86_packs_epi32_list, x86_castsi256_si128_list, x86_extracti128_list.
  rewrite Znth_agen by lia. rewrite xs_xu.
  assert (Hc : j = 0 \/ j = 1 \/ j = 2 \/ j = 3) by lia.
  assert (Hw : forall x y, wrap32 (x86_packs_epi32 x y) = x86_packs_epi32 x y)
    by (intros x y; unfold x86_packs_epi32, x86_h2w; apply wrap32_idem).
  destruct Hc as [Hc | [Hc | [Hc | Hc]]]; subst j;
    [change (0 <? 2) with true | change (1 <? 2) with true | change (2 <? 2) with false | change (3 <? 2) with false];
    cbv iota; rewrite ?Znth_agen by lia; rewrite Hw; reflexivity.
Qed.

Lemma pack_pair : forall a b, x86_h2w (sat16 a) (sat16 b) = x86_packs_epi32 a b. Proof. reflexivity. Qed.

Lemma pack_final_word : forall x0 x1 x2 x3,
  xs (xu (x86_packs_epi16 (x86_packs_epi32 x0 x1) (x86_packs_epi32 x2 x3)))
  = x86_le32 (sat8 (sat16 x0)) (sat8 (sat16 x1)) (sat8 (sat16 x2)) (sat8 (sat16 x3)).
Proof.
  intros. unfold x86_packs_epi32 at 1 2. unfold x86_packs_epi16.
  destruct (half_h2w (sat16 x0) (sat16 x1) (sat16_range _) (sat16_range _)) as [A0 A1].
  destruct (half_h2w (sat16 x2) (sat16 x3) (sat16_range _) (sat16_range _)) as [B0 B1].
  rewrite A0, A1, B0, B1. apply xs_le32.
Qed.

Lemma pack_store_lane : forall V j, Zlength V = 8 -> 0 <= j < 8 ->
  Znth j (x86_storeu_si64_list (x86_packs_epi16_list (x_pack V) (x_pack V))) 0 = rlane V j.
Proof.
  intros V j HV Hj. unfold x86_storeu_si64_list.
  assert (W0 : xs (Znth 0 (x86_packs_epi16_list (x_pack V) (x_pack V)) 0)
              = x86_le32 (rlane V 0) (rlane V 1) (rlane V 2) (rlane V 3)).
  { unfold x86_packs_epi16_list. rewrite Znth_agen by lia. change (0 <? 2) with true. cbv iota.
    rewrite (xs_pack_word V (2 * 0)), (xs_pack_word V (2 * 0 + 1)) by lia.
    rewrite pack_final_word. reflexivity. }
  assert (W1 : xs (Znth 1 (x86_packs_epi16_list (x_pack V) (x_pack V)) 0)
              = x86_le32 (rlane V 4) (rlane V 5) (rlane V 6) (rlane V 7)).
  { unfold x86_packs_epi16_list. rewrite Znth_agen by lia. change (1 <? 2) with true. cbv iota.
    rewrite (xs_pack_word V (2 * 1)), (xs_pack_word V (2 * 1 + 1)) by lia.
    rewrite pack_final_word. reflexivity. }
  unfold x86_st64. rewrite W0, W1.
  assert (I0 := sat8_range (sat16 (xs (Znth 0 V 0)))). assert (I1 := sat8_range (sat16 (xs (Znth 1 V 0)))).
  assert (I2 := sat8_range (sat16 (xs (Znth 2 V 0)))). assert (I3 := sat8_range (sat16 (xs (Znth 3 V 0)))).
  assert (I4 := sat8_range (sat16 (xs (Znth 4 V 0)))). assert (I5 := sat8_range (sat16 (xs (Znth 5 V 0)))).
  assert (I6 := sat8_range (sat16 (xs (Znth 6 V 0)))). assert (I7 := sat8_range (sat16 (xs (Znth 7 V 0)))).
  destruct (byte_le32 _ _ _ _ I0 I1 I2 I3) as [E0 [E1 [E2 E3]]].
  destruct (byte_le32 _ _ _ _ I4 I5 I6 I7) as [E4 [E5 [E6 E7]]].
  assert (Hc : j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7) by lia.
  fold (rlane V 0) (rlane V 1) (rlane V 2) (rlane V 3) (rlane V 4) (rlane V 5) (rlane V 6) (rlane V 7) in *.
  destruct Hc as [Hc | [Hc | [Hc | [Hc | [Hc | [Hc | [Hc | Hc]]]]]]]; subst j; cbn; assumption.
Qed.

Lemma Zlength_x_pipe : forall zpa zpb zpo pm nm lo hi mg VA VB, Zlength (x_pipe zpa zpb zpo pm nm lo hi mg VA VB) = 8.
Proof. intros. unfold x_pipe. apply Zlength_x86_sub_epi32_list. Qed.

Lemma block_prelu : forall zpa zpb zpo pm nm mn mx VA VB A B,
  Zlength A = 8 -> Zlength B = 8 ->
  (forall j, 0 <= j < 8 -> xs (Znth j VA 0) = Znth j A 0) ->
  (forall j, 0 <= j < 8 -> xs (Znth j VB 0) = Znth j B 0) ->
  x86_storeu_si64_list (x86_packs_epi16_list
      (x_pack (x_pipe zpa zpb zpo pm nm (fp32_of_Z (mn - zpo)) (fp32_of_Z (mx - zpo)) magic VA VB))
      (x_pack (x_pipe zpa zpb zpo pm nm (fp32_of_Z (mn - zpo)) (fp32_of_Z (mx - zpo)) magic VA VB)))
  = prelu_list zpa zpb zpo pm nm mn mx A B.
Proof.
  intros zpa zpb zpo pm nm mn mx VA VB A B HA HB HVA HVB.
  apply prelu_list_ext; [lia | rewrite Zlength_x86_storeu_si64_list; lia |].
  intros j Hj. rewrite HA in Hj.
  rewrite pack_store_lane by (try apply Zlength_x_pipe; lia).
  unfold rlane. rewrite (pipe_lane zpa zpb zpo pm nm mn mx VA VB (Znth j A 0) (Znth j B 0) j Hj (HVA j Hj) (HVB j Hj)).
  unfold prelu_elem. apply prelu_core_x86_rvv.
Qed.

(* ---- tail: partial stores of the packed bytes ---- *)
Definition x_final (V : list Z) : list Z := x86_packs_epi16_list (x_pack V) (x_pack V).

Lemma xfinal_w0 : forall V, xs (Znth 0 (x_final V) 0) = x86_le32 (rlane V 0) (rlane V 1) (rlane V 2) (rlane V 3).
Proof.
  intros V. unfold x_final, x86_packs_epi16_list. rewrite Znth_agen by lia. change (0 <? 2) with true. cbv iota.
  rewrite (xs_pack_word V (2 * 0)), (xs_pack_word V (2 * 0 + 1)) by lia.
  rewrite pack_final_word. reflexivity.
Qed.

Lemma xfinal_w1 : forall V, xs (Znth 1 (x_final V) 0) = x86_le32 (rlane V 4) (rlane V 5) (rlane V 6) (rlane V 7).
Proof.
  intros V. unfold x_final, x86_packs_epi16_list. rewrite Znth_agen by lia. change (1 <? 2) with true. cbv iota.
  rewrite (xs_pack_word V (2 * 1)), (xs_pack_word V (2 * 1 + 1)) by lia.
  rewrite pack_final_word. reflexivity.
Qed.

Lemma wrap32_mod : forall z, wrap32 (z mod 4294967296) = wrap32 z.
Proof. intro z. apply wrap32_congr with (k := - (z / 4294967296)). rewrite (Z.mod_eq z 4294967296) by lia. lia. Qed.

Lemma srli64_32_w0 : forall S, xs (Znth 0 (x86_srli_epi64_list S 32) 0) = xs (Znth 1 S 0).
Proof.
  intros S. unfold x86_srli_epi64_list. rewrite Znth_agen by lia. rewrite xs_xu.
  change (Z.even 0) with true. cbv iota.
  unfold x86_srli_epi64_lo. change (63 <? 32) with false. cbv iota.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 32) with 4294967296.
  change (0 + 1) with 1.
  set (lo := xs (Znth 0 S 0)). set (hi := xs (Znth 1 S 0)).
  replace ((lo mod 4294967296 + 4294967296 * (hi mod 4294967296)) / 4294967296) with (hi mod 4294967296).
  - rewrite Z.mod_mod by lia. rewrite wrap32_mod, wrap32_idem. unfold hi. apply wrap32_small, xs_range.
  - apply Zdiv_unique with (lo mod 4294967296); [| lia].
    pose proof (Z.mod_pos_bound lo 4294967296 ltac:(lia)). lia.
Qed.

(* psrld by 16 on a word that holds four int8 bytes: the upper two bytes come down, zero-extended *)
Lemma srli32_16_w0 : forall S c0 c1 c2 c3,
  -128 <= c0 <= 127 -> -128 <= c1 <= 127 -> -128 <= c2 <= 127 -> -128 <= c3 <= 127 ->
  xs (Znth 0 S 0) = x86_le32 c0 c1 c2 c3 ->
  xs (Znth 0 (x86_srli_epi32_list S 16) 0) = x86_le32 c2 c3 0 0.
Proof.
  intros S c0 c1 c2 c3 H0 H1 H2 H3 HS.
  unfold x86_srli_epi32_list. rewrite Znth_agen by lia. rewrite xs_xu.
  unfold x86_srli_epi32. change (31 <? 16) with false. cbv iota. rewrite HS.
  assert (R0 := Z.mod_pos_bound c0 256 ltac:(lia)). assert (R1 := Z.mod_pos_bound c1 256 ltac:(lia)).
  assert (R2 := Z.mod_pos_bound c2 256 ltac:(lia)). assert (R3 := Z.mod_pos_bound c3 256 ltac:(lia)).
  set (u0 := c0 mod 256) in *. set (u1 := c1 mod 256) in *. set (u2 := c2 mod 256) in *. set (u3 := c3 mod 256) in *.
  unfold x86_le32. fold u0 u1 u2 u3.
  replace (0 mod 256) with 0 by reflexivity.
  assert (HN : wrap32 (u0 + 256 * u1 + 65536 * u2 + 16777216 * u3) mod 4294967296 = u0 + 256 * u1 + 65536 * u2 + 16777216 * u3).
  { pose proof (xu_xs (u0 + 256 * u1 + 65536 * u2 + 16777216 * u3)) as X. unfold xu, xs in X. rewrite X. apply Z.mod_small. lia. }
  rewrite HN. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 16) with 65536.
  replace ((u0 + 256 * u1 + 65536 * u2 + 16777216 * u3) / 65536) with (u2 + 256 * u3).
  - rewrite wrap32_idem. f_equal. lia.
  - apply Zdiv_unique with (u0 + 256 * u1); lia.
Qed.

Lemma ubyte_of_byte0 : forall w, x86_ubyte w 0 = (x86_byte w 0) mod 256.
Proof.
  intro w. unfold x86_ubyte, x86_byte, wrap8. change (8 * 0) with 0. rewrite !Z.shiftr_0_r.
  rewrite (Z.mod_eq (w + 128) 256) by lia.
  replace (w + 128 - 256 * ((w + 128) / 256) - 128) with (w + (- ((w + 128) / 256)) * 256) by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma extract0_le32 : forall S c0 c1 c2 c3,
  -128 <= c0 <= 127 -> -128 <= c1 <= 127 -> -128 <= c2 <= 127 -> -128 <= c3 <= 127 ->
  xs (Znth 0 S 0) = x86_le32 c0 c1 c2 c3 ->
  x86_extract_epi8_val S 0 = c0 mod 256.
Proof.
  intros S c0 c1 c2 c3 H0 H1 H2 H3 HS.
  unfold x86_extract_epi8_val, x86_extract_epi8. change (0 / 4 =? 0) with true. cbv iota.
  change (0 mod 4) with 0. rewrite HS, ubyte_of_byte0.
  destruct (byte_le32 _ _ _ _ H0 H1 H2 H3) as [E0 _]. rewrite E0. reflexivity.
Qed.

Lemma byte_le32_0 : forall b0 b1 b2 b3, -128 <= b0 <= 127 -> -128 <= b1 <= 127 -> -128 <= b2 <= 127 -> -128 <= b3 <= 127 ->
  x86_byte (x86_le32 b0 b1 b2 b3) 0 = b0.
Proof. intros. apply byte_le32; auto. Qed.

(* the bytes of the stores *)
Lemma st32_bytes : forall S c0 c1 c2 c3,
  -128 <= c0 <= 127 -> -128 <= c1 <= 127 -> -128 <= c2 <= 127 -> -128 <= c3 <= 127 ->
  xs (Znth 0 S 0) = x86_le32 c0 c1 c2 c3 -> x86_storeu_si32_list S = [c0; c1; c2; c3].
Proof.
  intros S c0 c1 c2 c3 H0 H1 H2 H3 HS. unfold x86_storeu_si32_list, x86_st32. rewrite HS.
  destruct (byte_le32 _ _ _ _ H0 H1 H2 H3) as [E0 [E1 [E2 E3]]]. rewrite E0, E1, E2, E3. reflexivity.
Qed.

Lemma st16_bytes : forall S c0 c1 c2 c3,
  -128 <= c0 <= 127 -> -128 <= c1 <= 127 -> -128 <= c2 <= 127 -> -128 <= c3 <= 127 ->
  xs (Znth 0 S 0) = x86_le32 c0 c1 c2 c3 -> x86_storeu_si16_list S = [c0; c1].
Proof.
  intros S c0 c1 c2 c3 H0 H1 H2 H3 HS. unfold x86_storeu_si16_list, x86_st16. rewrite HS.
  destruct (byte_le32 _ _ _ _ H0 H1 H2 H3) as [E0 [E1 [E2 E3]]]. rewrite E0, E1. reflexivity.
Qed.

Lemma st64_bytes : forall V, Zlength V = 8 -> x86_storeu_si64_list (x_final V) = [rlane V 0; rlane V 1; rlane V 2; rlane V 3; rlane V 4; rlane V 5; rlane V 6; rlane V 7].
Proof.
  intros V HV. unfold x86_storeu_si64_list. rewrite xfinal_w0, xfinal_w1. unfold x86_st64. unfold rlane.
  assert (I0 := sat8_range (sat16 (xs (Znth 0 V 0)))). assert (I1 := sat8_range (sat16 (xs (Znth 1 V 0)))).
  assert (I2 := sat8_range (sat16 (xs (Znth 2 V 0)))). assert (I3 := sat8_range (sat16 (xs (Znth 3 V 0)))).
  assert (I4 := sat8_range (sat16 (xs (Znth 4 V 0)))). assert (I5 := sat8_range (sat16 (xs (Znth 5 V 0)))).
  assert (I6 := sat8_range (sat16 (xs (Znth 6 V 0)))). assert (I7 := sat8_range (sat16 (xs (Znth 7 V 0)))).
  destruct (byte_le32 _ _ _ _ I0 I1 I2 I3) as [E0 [E1 [E2 E3]]].
  destruct (byte_le32 _ _ _ _ I4 I5 I6 I7) as [E4 [E5 [E6 E7]]].
  rewrite E0, E1, E2, E3, E4, E5, E6, E7. reflexivity.
Qed.
