From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C08 Require Import Qs8Spec FixedBridge.
Import ListNotations.
Open Scope Z_scope.
Module R := RvvModel.

Lemma signed8_id : forall x, -128 <= x <= 127 -> R.s8 x = x.
Proof. intros x H. change (NeonLib.s8 (NeonLib.w8 x)=x). apply s8_w8; lia. Qed.
Lemma signed16_id : forall x, -32768 <= x <= 32767 -> R.s16 x = x.
Proof. intros x H. change (NeonLib.s16 (NeonLib.w16 x)=x). apply s16_w16; lia. Qed.
Lemma s8_u8 : forall x, R.s8 (R.u8 x) = R.s8 x.
Proof. intros. unfold R.s8,R.u8. rewrite Z.mod_mod by lia. reflexivity. Qed.
Lemma s16_u16 : forall x, R.s16 (R.u16 x) = R.s16 x.
Proof. intros. unfold R.s16,R.u16. rewrite Z.mod_mod by lia. reflexivity. Qed.
Lemma clamp_range : forall lo hi x, lo <= hi -> lo <= R.clampZ lo hi x <= hi.
Proof.
  intros lo hi x H. unfold R.clampZ. split; [apply Z.le_max_l|].
  apply Z.max_lub; [lia|apply Z.le_min_l].
Qed.

Definition rvv_chunk N vl azp bzp am bm sh ozp omin omax A B
  Ta8 Ta32 Tb8 Tacc1 Tb32 Tacc2 Th1 Th2 To Tmax Tmin : list Z :=
  let a8 := R.rv_vle_s8_list vl A ++ Ta8 in
  let a32 := R.rv_vsext_vf4_list vl a8 ++ Ta32 in
  let b8 := R.rv_vle_s8_list vl B ++ Tb8 in
  let base := R.rv_vmv_v_x_u32_list N (-azp*am-bzp*bm) in
  let r1 := R.rv_vmadd32_list vl a32 base am ++ Tacc1 in
  let b32 := R.rv_vsext_vf4_list vl b8 ++ Tb32 in
  let r2 := R.rv_vmacc32_list vl r1 b32 bm ++ Tacc2 in
  let h1 := R.rv_vnclip_32_16_general_list vl r2 sh 0 ++ Th1 in
  let h2 := R.rv_vsadd16_list vl h1 ozp ++ Th2 in
  let o1 := R.rv_vnclip_16_8_general_list vl h2 0 2 ++ To in
  let o2 := R.rv_vmax_s8_list vl o1 omin ++ Tmax in
  let o3 := R.rv_vmin_s8_list vl o2 omax ++ Tmin in
  R.rv_vse_s8_list vl o3.

Lemma rvv_finish_math : forall acc sh ozp omin omax,
  0 <= acc < 4294967296 -> 1 <= sh <= 30 ->
  -32768 <= ozp <= 32767 -> -128 <= omin <= 127 -> -128 <= omax <= 127 ->
  R.s8 (R.u8 (Z.min
    (R.s8 (R.u8 (Z.max
      (R.s8 (R.rv_clip16_8
        (R.u16 (R.clampZ (-32768) 32767 (R.s16 (R.rv_clip32_16 acc sh 0)+R.s16 ozp))) 0 2))
      (R.s8 omin)))) (R.s8 omax))) =
  Z.min omax (Z.max omin (R.clampZ (-128) 127
    (R.clampZ (-32768) 32767 (R.clampZ (-32768) 32767
       ((R.s32 acc + 2^(sh-1))/2^sh)+ozp)))).
Proof.
  intros acc sh ozp omin omax Ha Hs Hz Hmin Hmax.
  rewrite (signed8_id omin), (signed8_id omax), (signed16_id ozp) by lia.
  rewrite R.rv_clip16_8_shift0. unfold R.rv_nclip16_8.
  rewrite s16_u16, signed16_id by (apply clamp_range; lia).
  unfold R.rv_clip32_16. rewrite (Z.mod_small sh 32) by lia.
  rewrite rnu_formula by lia.
  rewrite s16_u16, signed16_id by (apply clamp_range; lia).
  set (q := R.clampZ (-128) 127 (R.clampZ (-32768) 32767
      (R.clampZ (-32768) 32767 ((R.s32 acc+2^(sh-1))/2^sh)+ozp))).
  assert (Hq : -128 <= q <= 127) by (unfold q; apply clamp_range; lia).
  rewrite (s8_u8 q), (signed8_id q) by lia.
  assert (Hm : -128 <= Z.max q omin <= 127).
  { split; [eapply Z.le_trans; [exact (proj1 Hq)|apply Z.le_max_l]|apply Z.max_lub; lia]. }
  rewrite (s8_u8 (Z.max q omin)), (signed8_id (Z.max q omin)) by lia.
  assert (Hf : -128 <= Z.min (Z.max q omin) omax <= 127).
  { split; [apply Z.min_glb; lia|eapply Z.le_trans; [apply Z.le_min_r|lia]]. }
  rewrite (s8_u8 (Z.min (Z.max q omin) omax)), (signed8_id (Z.min (Z.max q omin) omax)) by lia.
  rewrite Z.max_comm, Z.min_comm. reflexivity.
Qed.

Lemma rvv_chunk_nth : forall N vl azp bzp am bm sh ozp omin omax A B
  Ta8 Ta32 Tb8 Tacc1 Tb32 Tacc2 Th1 Th2 To Tmax Tmin j,
  0 <= j < vl -> vl <= N -> 1 <= sh <= 30 ->
  -32768 <= ozp <= 32767 -> -128 <= omin <= 127 -> -128 <= omax <= 127 ->
  -128 <= Znth j A 0 <= 127 -> -128 <= Znth j B 0 <= 127 ->
  Znth j (rvv_chunk N vl azp bzp am bm sh ozp omin omax A B
    Ta8 Ta32 Tb8 Tacc1 Tb32 Tacc2 Th1 Th2 To Tmax Tmin) 0 =
  qs8_lane azp bzp am bm sh ozp omin omax (Znth j A 0) (Znth j B 0).
Proof.
  intros N vl azp bzp am bm sh ozp omin omax A B
    Ta8 Ta32 Tb8 Tacc1 Tb32 Tacc2 Th1 Th2 To Tmax Tmin j Hj HN Hsh Hz Hmin Hmax HA HB.
  unfold rvv_chunk, R.rv_vse_s8_list, R.rv_vmin_s8_list, R.rv_vmax_s8_list,
    R.rv_vnclip_16_8_general_list, R.rv_vsadd16_list, R.rv_vnclip_32_16_general_list,
    R.rv_vmacc32_list, R.rv_vmadd32_list, R.rv_vmv_v_x_u32_list,
    R.rv_vsext_vf4_list, R.rv_vle_s8_list, R.vmap1, R.vmap2.
  repeat first [rewrite R.Znth_vgen by lia |
    rewrite app_Znth1 by (rewrite R.Zlength_vgen by lia; lia)].
  unfold R.rv_sext8_32.
  rewrite (s8_u8 (Znth j A 0)), (s8_u8 (Znth j B 0)).
  rewrite (signed8_id (Znth j A 0)), (signed8_id (Znth j B 0)) by lia.
  fold (FixedBridge.fixed_acc_bits azp bzp am bm (Znth j A 0) (Znth j B 0)).
  rewrite rvv_finish_math by
    (try (unfold FixedBridge.fixed_acc_bits,R.u32; apply Z.mod_pos_bound); lia).
  unfold qs8_lane, qs8_acc.
  rewrite FixedBridge.fixed_accumulator_modulo.
  unfold FixedBridge.neon_acc_bits, NeonLib.w32.
  rewrite Z.add_mod_idemp_l by lia.
  reflexivity.
Qed.

Print Assumptions rvv_finish_math.
Print Assumptions rvv_chunk_nth.

Lemma rvv_chunk_length : forall N vl azp bzp am bm sh ozp omin omax A B
  Ta8 Ta32 Tb8 Tacc1 Tb32 Tacc2 Th1 Th2 To Tmax Tmin,
  0 <= vl -> Zlength (rvv_chunk N vl azp bzp am bm sh ozp omin omax A B
    Ta8 Ta32 Tb8 Tacc1 Tb32 Tacc2 Th1 Th2 To Tmax Tmin) = vl.
Proof. intros. unfold rvv_chunk. apply R.Zlength_vse_s8. lia. Qed.

Lemma rvv_chunk_as_vgen : forall N vl azp bzp am bm sh ozp omin omax A B
  Ta8 Ta32 Tb8 Tacc1 Tb32 Tacc2 Th1 Th2 To Tmax Tmin,
  0 <= vl <= N -> 1 <= sh <= 30 -> -32768 <= ozp <= 32767 ->
  -128 <= omin <= 127 -> -128 <= omax <= 127 ->
  (forall j, 0 <= j < vl -> -128 <= Znth j A 0 <= 127) ->
  (forall j, 0 <= j < vl -> -128 <= Znth j B 0 <= 127) ->
  rvv_chunk N vl azp bzp am bm sh ozp omin omax A B
    Ta8 Ta32 Tb8 Tacc1 Tb32 Tacc2 Th1 Th2 To Tmax Tmin =
  R.vgen vl (fun j => qs8_lane azp bzp am bm sh ozp omin omax (Znth j A 0) (Znth j B 0)).
Proof.
  intros N vl azp bzp am bm sh ozp omin omax A B
    Ta8 Ta32 Tb8 Tacc1 Tb32 Tacc2 Th1 Th2 To Tmax Tmin Hvl Hsh Hz Hmin Hmax HA HB.
  apply (list_eq_nth Z _ _ 0).
  - apply Nat2Z.inj. rewrite <- !Zlength_correct.
    rewrite rvv_chunk_length, R.Zlength_vgen by lia. reflexivity.
  - intros n Hn.
    assert (Hj : 0 <= Z.of_nat n < vl).
    { pose proof (rvv_chunk_length N vl azp bzp am bm sh ozp omin omax A B
        Ta8 Ta32 Tb8 Tacc1 Tb32 Tacc2 Th1 Th2 To Tmax Tmin ltac:(lia)).
      rewrite Zlength_correct in H. lia. }
    assert (HZ : forall l, nth n l 0 = Znth (Z.of_nat n) l 0).
    { intro l. unfold Znth. rewrite Nat2Z.id. reflexivity. }
    rewrite (HZ (rvv_chunk N vl azp bzp am bm sh ozp omin omax A B
      Ta8 Ta32 Tb8 Tacc1 Tb32 Tacc2 Th1 Th2 To Tmax Tmin)).
    rewrite (HZ (R.vgen vl (fun j => qs8_lane azp bzp am bm sh ozp omin omax (Znth j A 0) (Znth j B 0)))).
    rewrite rvv_chunk_nth by (try apply HA; try apply HB; lia).
    rewrite R.Znth_vgen by lia. reflexivity.
Qed.

Lemma qs8_vgen_sublist : forall vl azp bzp am bm sh ozp omin omax A B,
  0 <= vl <= Zlength A -> vl <= Zlength B ->
  R.vgen vl (fun j => qs8_lane azp bzp am bm sh ozp omin omax (Znth j A 0) (Znth j B 0)) =
  qs8_list azp bzp am bm sh ozp omin omax (sublist 0 vl A) (sublist 0 vl B).
Proof.
  intros vl azp bzp am bm sh ozp omin omax A B HA HB.
  apply (list_eq_nth Z _ _ 0).
  - apply Nat2Z.inj. rewrite <- !Zlength_correct, R.Zlength_vgen by lia.
    rewrite Zlength_correct, qs8_length, Nat2Z.inj_min.
    rewrite <- !Zlength_correct, !Zlength_sublist by lia. lia.
  - intros n Hn.
    assert (Hj : 0 <= Z.of_nat n < vl).
    { pose proof (R.Zlength_vgen vl (fun j => qs8_lane azp bzp am bm sh ozp omin omax (Znth j A 0) (Znth j B 0)) ltac:(lia)) as H.
      rewrite Zlength_correct in H. lia. }
    assert (HZ : forall l, nth n l 0 = Znth (Z.of_nat n) l 0).
    { intro l. unfold Znth. rewrite Nat2Z.id. reflexivity. }
    rewrite (HZ (R.vgen vl (fun j => qs8_lane azp bzp am bm sh ozp omin omax (Znth j A 0) (Znth j B 0)))).
    rewrite (HZ (qs8_list azp bzp am bm sh ozp omin omax (sublist 0 vl A) (sublist 0 vl B))).
    rewrite R.Znth_vgen by lia.
    rewrite qs8_Znth by (rewrite ?Zlength_sublist; lia).
    rewrite !Znth_sublist0 by lia. reflexivity.
Qed.

Print Assumptions rvv_chunk_as_vgen.
Print Assumptions qs8_vgen_sublist.

Lemma qs8_vgen_window : forall k vl na nb azp bzp am bm sh ozp omin omax A B,
  0 <= k -> 0 <= vl -> k+vl <= na -> k+vl <= nb ->
  na <= Zlength A -> nb <= Zlength B ->
  R.vgen vl (fun j => qs8_lane azp bzp am bm sh ozp omin omax
    (Znth j (sublist k na A) 0) (Znth j (sublist k nb B) 0)) =
  qs8_list azp bzp am bm sh ozp omin omax (sublist k (k+vl) A) (sublist k (k+vl) B).
Proof.
  intros k vl na nb azp bzp am bm sh ozp omin omax A B Hk Hv Ha Hb Hla Hlb.
  apply (list_eq_nth Z _ _ 0).
  - apply Nat2Z.inj. rewrite <- !Zlength_correct, R.Zlength_vgen by lia.
    rewrite Zlength_correct, qs8_length, Nat2Z.inj_min.
    rewrite <- !Zlength_correct, !Zlength_sublist by lia. lia.
  - intros n Hn.
    assert (Hj : 0 <= Z.of_nat n < vl).
    { pose proof (R.Zlength_vgen vl (fun j => qs8_lane azp bzp am bm sh ozp omin omax
        (Znth j (sublist k na A) 0) (Znth j (sublist k nb B) 0)) ltac:(lia)) as H.
      rewrite Zlength_correct in H. lia. }
    assert (HZ : forall l, nth n l 0 = Znth (Z.of_nat n) l 0).
    { intro l. unfold Znth. rewrite Nat2Z.id. reflexivity. }
    rewrite (HZ (R.vgen vl (fun j => qs8_lane azp bzp am bm sh ozp omin omax
      (Znth j (sublist k na A) 0) (Znth j (sublist k nb B) 0)))).
    rewrite (HZ (qs8_list azp bzp am bm sh ozp omin omax (sublist k (k+vl) A) (sublist k (k+vl) B))).
    rewrite R.Znth_vgen by lia.
    rewrite qs8_Znth by (rewrite ?Zlength_sublist; lia).
    rewrite !Znth_sublist by lia. reflexivity.
Qed.

Theorem rvv_prefix_step : forall N k vl na nb azp bzp am bm sh ozp omin omax A B
  Ta8 Ta32 Tb8 Tacc1 Tb32 Tacc2 Th1 Th2 To Tmax Tmin,
  0 <= k -> 0 <= vl <= N -> k+vl <= na -> k+vl <= nb ->
  na <= Zlength A -> nb <= Zlength B -> 1 <= sh <= 30 ->
  -32768 <= ozp <= 32767 -> -128 <= omin <= 127 -> -128 <= omax <= 127 ->
  (forall j, 0 <= j < na -> -128 <= Znth j A 0 <= 127) ->
  (forall j, 0 <= j < nb -> -128 <= Znth j B 0 <= 127) ->
  qs8_list azp bzp am bm sh ozp omin omax (sublist 0 k A) (sublist 0 k B) ++
  rvv_chunk N vl azp bzp am bm sh ozp omin omax (sublist k na A) (sublist k nb B)
    Ta8 Ta32 Tb8 Tacc1 Tb32 Tacc2 Th1 Th2 To Tmax Tmin =
  qs8_list azp bzp am bm sh ozp omin omax (sublist 0 (k+vl) A) (sublist 0 (k+vl) B).
Proof.
  intros N k vl na nb azp bzp am bm sh ozp omin omax A B
    Ta8 Ta32 Tb8 Tacc1 Tb32 Tacc2 Th1 Th2 To Tmax Tmin
    Hk Hv Ha Hb Hla Hlb Hsh Hz Hmin Hmax RA RB.
  rewrite rvv_chunk_as_vgen by
    (try lia; intros j Hj; rewrite Znth_sublist by lia; first [apply RA | apply RB]; lia).
  rewrite qs8_vgen_window by lia.
  rewrite (sublist_split 0 (k+vl) k A), (sublist_split 0 (k+vl) k B) by lia.
  symmetry. apply qs8_app. apply Nat2Z.inj.
  rewrite <- !Zlength_correct, !Zlength_sublist by lia. reflexivity.
Qed.

Print Assumptions qs8_vgen_window.
Print Assumptions rvv_prefix_step.

