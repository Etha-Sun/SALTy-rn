From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN IEEE754.Binary.
From C27 Require Import Model FloatComm.
Import ListNotations.
Local Open Scope Z_scope.
Lemma nan_tests_same : forall z, 0<=z -> isnan z=isnan32 z.
Proof.
 intros z Hz. assert(H:isnan z=true <-> isnan32 z=true).
 { rewrite isnan32_fields by exact Hz. unfold isnan,fexp,fman.
   rewrite andb_true_iff,negb_true_iff,Z.eqb_eq,Z.eqb_neq.
   pose proof(Z.mod_pos_bound z 8388608 ltac:(lia));lia. }
 destruct(isnan z);destruct(isnan32 z);intuition congruence.
Qed.

Lemma lrelu_split : forall c X k m,
  0 <= k <= m -> m <= Zlength X ->
  lrelu_values c (sublist 0 k X) ++ lrelu_values c (sublist k m X) =
  lrelu_values c (sublist 0 m X).
Proof.
  intros c X k m H Hm. unfold lrelu_values. rewrite <- map_app.
  f_equal. symmetry. apply sublist_split; lia.
Qed.
(* NaN-aware multiplication facts (no NaN-free hypotheses anywhere in this file). *)
Lemma nl_mul_range : forall x y,
  0 <= x < 4294967296 -> 0 <= y < 4294967296 -> 0 <= nl_fmul x y < 4294967296.
Proof.
 intros x y Hx Hy. unfold nl_fmul, nl_fbin, nl_procnan.
 destruct (issnan x); [apply quiet_range;assumption|].
 destruct (issnan y); [apply quiet_range;assumption|].
 destruct (isnan x); [assumption|]. destruct (isnan y); [assumption|].
 destruct (isnan (bits32 (fp32_mul (of32 x) (of32 y)))) ; [unfold DEFNAN;lia|apply bits32_range].
Qed.
Lemma fp32_mul_nan_l : forall x y,
  Binary.is_nan 24 128 x = true -> Binary.is_nan 24 128 (fp32_mul x y) = true.
Proof.
  intros x y H. destruct x; simpl in H; try discriminate.
  destruct y; reflexivity.
Qed.
Lemma fp32_mul_nan_r : forall x y,
  Binary.is_nan 24 128 y = true -> Binary.is_nan 24 128 (fp32_mul x y) = true.
Proof. intros. rewrite qs8_fp32_mul_comm. apply fp32_mul_nan_l; assumption. Qed.
Lemma isnan_equiv : forall z, 0 <= z < 4294967296 -> isnan32 z = isnan z.
Proof. intros. unfold isnan32. apply isnan_arith; assumption. Qed.
Lemma neon_mul_nan : forall x y,
  0 <= x < 4294967296 -> 0 <= y < 4294967296 ->
  nan_eqv (nl_fmul x y) (bits32 (fp32_mul (of32 x) (of32 y))).
Proof.
  intros x y Hx Hy. unfold nl_fmul, nl_fbin, nl_procnan.
  assert (Nx : isnan x = true -> isnan32 (bits32 (fp32_mul (of32 x) (of32 y))) = true).
  { intros H. apply nan_bits_isnan32. apply fp32_mul_nan_l. apply nan_of32; lia || assumption. }
  assert (Ny : isnan y = true -> isnan32 (bits32 (fp32_mul (of32 x) (of32 y))) = true).
  { intros H. apply nan_bits_isnan32. apply fp32_mul_nan_r. apply nan_of32; lia || assumption. }
  destruct (issnan x) eqn:Sx.
  - unfold issnan in Sx. apply andb_true_iff in Sx. destruct Sx as [Nx' _].
    right. split; [rewrite isnan_equiv; [apply isnan_quiet; assumption | ] | apply Nx; auto].
    unfold quiet. destruct (fman x <? 4194304) eqn:E; [|exact Hx].
    apply Z.ltb_lt in E. unfold fman in E.
    pose proof (Z.div_mod x 8388608 ltac:(lia)).
    apply isnan_fields in Nx'. destruct Nx' as [He Hm].
    pose proof (Z.mod_pos_bound x 8388608 ltac:(lia)).
    pose proof (Z.mod_pos_bound (x/8388608) 256 ltac:(lia)).
    split; [lia|].
    assert (x/8388608 < 512) by lia. lia.
  - destruct (issnan y) eqn:Sy.
    + unfold issnan in Sy. apply andb_true_iff in Sy. destruct Sy as [Ny' _].
      right. split; [|apply Ny;auto].
      (* Convert the quieted payload through the field-based NaN predicate. *)
      apply (proj2 (isnan32_fields (quiet y) ltac:(unfold quiet; destruct (fman y <? 4194304); lia))).
      pose proof (isnan_quiet y Hy Ny') as Q. apply isnan_fields in Q. destruct Q as [He Hm].
      split; [exact He|]. pose proof (Z.mod_pos_bound (quiet y) 8388608 ltac:(lia)); lia.
    + destruct (isnan x) eqn:Ex.
      * right; split; [rewrite isnan_equiv by assumption; assumption | apply Nx; auto].
      * destruct (isnan y) eqn:Ey.
        -- right; split; [rewrite isnan_equiv by assumption; assumption | apply Ny; auto].
        -- destruct (isnan (bits32 (fp32_mul (of32 x) (of32 y)))) eqn:Er.
           ++ right; split; [reflexivity|rewrite isnan_equiv by apply bits32_range; assumption].
           ++ left; reflexivity.
Qed.

Lemma signed_mask : forall x,
  RvvModel.rv_slt32 (RvvModel.bits32 x) 0 =
  if RvvModel.sign32 (RvvModel.bits32 x) then 1 else 0.
Proof.
  intros x. pose proof (RvvModel.bits32_range x) as H.
  unfold rv_slt32, RvvModel.s32, sign32, b2z.
  rewrite Z.mod_small by lia. cbn.
  destruct (RvvModel.bits32 x <? 2147483648) eqn:E;
  destruct (2147483648 <=? RvvModel.bits32 x) eqn:F;
  apply Z.ltb_lt in E || apply Z.ltb_ge in E;
  apply Z.leb_le in F || apply Z.leb_gt in F;
  try lia;
  destruct (RvvModel.bits32 x <? 0) eqn:G;
  try (apply Z.ltb_lt in G; lia); try reflexivity;
  destruct (RvvModel.bits32 x - 4294967296 <? 0) eqn:Hneg;
  try reflexivity; apply Z.ltb_ge in Hneg; lia.
Qed.

Lemma map_nth_fp : forall (f:fp32->fp32) X j,
  0 <= j < Zlength X ->
  Znth j (map f X) (RvvModel.of32 0) = f (Znth j X (RvvModel.of32 0)).
Proof.
  intros f X j H. unfold Znth.
  rewrite (nth_indep (map f X) (RvvModel.of32 0) (f (RvvModel.of32 0))).
  - apply map_nth.
  - rewrite map_length. rewrite Zlength_correct in H. lia.
Qed.

Lemma rv_lrelu_block : forall c X vl T0 T1 T2,
  0 <= vl <= Zlength X ->
  rv_vse_f32_list vl
    (rv_vfmul_mu_list vl
      (rv_vmslt_vx_list vl (rv_vreinterpret (rv_vle_f32_list vl X ++ T0)) 0 ++ T1)
      (rv_vle_f32_list vl X ++ T0) (RvvModel.bits32 c) ++ T2) =
  lrelu_values c (sublist 0 vl X).
Proof.
  intros c X vl T0 T1 T2 Hv.
  apply (proj2 (list_eq_ext _ _ (RvvModel.of32 0))). split.
  - unfold rv_vse_f32_list. rewrite Zlength_vgen by lia.
    rewrite lrelu_values_length, Zlength_sublist; lia.
  - intros j Hj. unfold rv_vse_f32_list in Hj |- *.
    rewrite Zlength_vgen in Hj by lia. rewrite Znth_vgen by lia.
    rewrite app_Znth1 by (rewrite Zlength_vfmul_mu by lia; lia).
    unfold rv_vfmul_mu_list. rewrite Znth_vgen by lia.
    rewrite app_Znth1 by (unfold rv_vmslt_vx_list, vmap1; rewrite Zlength_vgen by lia; lia).
    unfold rv_vmslt_vx_list, vmap1, rv_vreinterpret.
    rewrite Znth_vgen by lia.
    rewrite app_Znth1 by (unfold rv_vle_f32_list; rewrite Zlength_vgen by lia; lia).
    unfold rv_vle_f32_list. rewrite Znth_vgen by lia.
    rewrite signed_mask.
    unfold lrelu_values. rewrite map_nth_fp by (rewrite Zlength_sublist; lia).
    rewrite Znth_sublist by lia. replace (j+0) with j by lia.
    unfold lrelu_lane.
    destruct (sign32 (RvvModel.bits32 (Znth j X (RvvModel.of32 0)))); reflexivity.
Qed.

Lemma load_reinterpret : forall W,
  n_vreinterpretq_s32_f32 (n_vld1q_f32 W) = n_vld1q_f32 W.
Proof.
  intros W. apply regcast_same; [lia | reflexivity |].
  change (Forall (fun x => 0 <= x < 4294967296)
    [bits32 (Znth 0 W (of32 0)); bits32 (Znth 1 W (of32 0));
     bits32 (Znth 2 W (of32 0)); bits32 (Znth 3 W (of32 0))]).
  repeat constructor; apply NeonLib.bits32_range.
Qed.

Lemma neon_signed_mask : forall x,
  0 <= x < 4294967296 ->
  nl_clt32 x 0 = if RvvModel.sign32 x then 4294967295 else 0.
Proof.
  intros x H. unfold nl_clt32, NeonLib.s32, RvvModel.sign32.
  rewrite Z.mod_small by lia. cbn.
  destruct (x <? 2147483648) eqn:E;
  destruct (2147483648 <=? x) eqn:F;
  apply Z.ltb_lt in E || apply Z.ltb_ge in E;
  apply Z.leb_le in F || apply Z.leb_gt in F;
  try lia;
  destruct (x <? 0) eqn:G;
  try (apply Z.ltb_lt in G; lia); try reflexivity;
  destruct (x - 4294967296 <? 0) eqn:Hneg;
  try reflexivity; apply Z.ltb_ge in Hneg; lia.
Qed.

Lemma bsl_zero : forall a b, 0 <= b < 4294967296 -> nl_bsl32 0 a b = b.
Proof.
  intros a b H. unfold nl_bsl32.
  rewrite Z.land_0_l, Z.lxor_0_l, Z.lor_0_l, Z.land_comm.
  rewrite <- w32_ones. unfold w32. apply Z.mod_small; lia.
Qed.

Lemma bsl_ones : forall a b, 0 <= a < 4294967296 -> nl_bsl32 4294967295 a b = a.
Proof.
  intros a b H. unfold nl_bsl32.
  rewrite Z.lxor_nilpotent, Z.land_0_l, Z.lor_0_r, Z.land_comm.
  rewrite <- w32_ones. unfold w32. apply Z.mod_small; lia.
Qed.

Lemma lane_mul_val : forall A B R j x y,
  0<=j<4 -> lane j A=bits32 x -> lane j B=bits32 y -> n_vmulq_f32_rel A B R ->
  lane j R = nl_fmul (bits32 x) (bits32 y) \/ lane j R = nl_fmul (bits32 y) (bits32 x).
Proof.
  intros A B R j x y Hj HA HB HR.
  apply n_vmulq_f32_rel_iff in HR. destruct HR as [HR|HR]; subst R;
  [left|right]; unfold n_vmulq_f32, map2; unfold lane at 1; rewrite Znth_ngen by lia;
  rewrite ?HA, ?HB; reflexivity.
Qed.

(* One lane of vmulq (either operand order) is an fp32 product up to nan_eqv, and stays a 32-bit word. *)
Lemma lane_mul_nan : forall A B R j x y,
  0<=j<4 -> lane j A=bits32 x -> lane j B=bits32 y -> n_vmulq_f32_rel A B R ->
  0 <= lane j R < 4294967296 /\ nan_eqv (lane j R) (rv_fmul (bits32 x) (bits32 y)).
Proof.
  intros A B R j x y Hj HA HB HR.
  destruct (lane_mul_val _ _ _ _ _ _ Hj HA HB HR) as [E|E]; rewrite E; split.
  - apply nl_mul_range; apply bits32_range.
  - eapply nan_eqv_trans; [apply neon_mul_nan; apply bits32_range|].
    rewrite !of32_bits32. apply fp32_mul_nan_eqv.
  - apply nl_mul_range; apply bits32_range.
  - eapply nan_eqv_trans; [apply neon_mul_nan; apply bits32_range|].
    rewrite !of32_bits32, qs8_fp32_mul_comm. apply fp32_mul_nan_eqv.
Qed.

Lemma rv_lrelu_block_slice : forall c X k total vl T0 T1 T2,
  0 <= k -> 0 <= vl -> k+vl <= total -> total <= Zlength X ->
  rv_vse_f32_list vl
    (rv_vfmul_mu_list vl
      (rv_vmslt_vx_list vl (rv_vreinterpret (rv_vle_f32_list vl (sublist k total X) ++ T0)) 0 ++ T1)
      (rv_vle_f32_list vl (sublist k total X) ++ T0) (RvvModel.bits32 c) ++ T2) =
  lrelu_values c (sublist k (k+vl) X).
Proof.
  intros. rewrite rv_lrelu_block by (rewrite Zlength_sublist; lia).
  f_equal. apply (proj2 (list_eq_ext _ _ (RvvModel.of32 0))). split.
  - rewrite !Zlength_sublist by (try rewrite Zlength_sublist; lia). lia.
  - intros j Hj. rewrite Zlength_sublist in Hj by (rewrite Zlength_sublist; lia).
    rewrite !Znth_sublist by (try rewrite Zlength_sublist; lia).
    f_equal. lia.
Qed.

Lemma lrelu_prefix : forall c X k m,
  0 <= k <= m -> m <= Zlength X ->
  sublist 0 k (lrelu_values c (sublist 0 m X)) = lrelu_values c (sublist 0 k X).
Proof.
  intros c X k m Hk Hm.
  apply (proj2 (list_eq_ext _ _ (RvvModel.of32 0))). split.
  - rewrite Zlength_sublist by (try rewrite lrelu_values_length; try rewrite Zlength_sublist; lia).
    rewrite lrelu_values_length, Zlength_sublist by lia. lia.
  - intros j Hj.
    rewrite Zlength_sublist in Hj by (try rewrite lrelu_values_length; try rewrite Zlength_sublist; lia).
    rewrite Znth_sublist by (try rewrite lrelu_values_length; try rewrite Zlength_sublist; lia).
    unfold lrelu_values. rewrite !map_nth_fp by (rewrite Zlength_sublist; lia).
    rewrite !Znth_sublist by lia. replace (j+0+0) with (j+0) by lia. reflexivity.
Qed.

Lemma vsl_app_small : forall N vf n,
  vsl_ok N vf -> 0 < n <= N -> vsl_app vf n = n.
Proof.
  intros N vf n H Hn. specialize (H n ltac:(lia)).
  unfold vsetvl_rel in H. unfold vsl_app.
  destruct H as [[? ?] | [[? [? [? ?]]] | [? ?]]]; lia.
Qed.
