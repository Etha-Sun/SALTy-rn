From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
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
Lemma nonnan_nan_eqv_eq : forall x y,
 0<=x -> isnan x=false -> nan_eqv x y -> x=y.
Proof.
 intros x y Hx Hn [H|[H H']];auto.
 rewrite <- nan_tests_same in H by assumption;congruence.
Qed.
Lemma rv_mul_qcp : forall x y, isnan(bits32(fp32_mul x y))=false ->
 rv_fmul(bits32 x)(bits32 y)=bits32(fp32_mul x y).
Proof.
 intros x y H. symmetry. exact (nonnan_nan_eqv_eq _ _ (proj1 (RvvModel.bits32_range (fp32_mul x y))) H (fp32_mul_nan_eqv x y)).
Qed.
Lemma neon_mul_qcp : forall x y,
 isnan(bits32 x)=false -> isnan(bits32 y)=false ->
 isnan(bits32(fp32_mul x y))=false ->
 nl_fmul(bits32 x)(bits32 y)=bits32(fp32_mul x y).
Proof. intros;rewrite nl_fmul_nonnan by (rewrite ?NeonLib.of32_bits32;assumption).
 rewrite !NeonLib.of32_bits32;reflexivity. Qed.
Lemma neon_mul_swap_qcp : forall x y,
 isnan(bits32 x)=false -> isnan(bits32 y)=false ->
 isnan(bits32(fp32_mul x y))=false ->
 nl_fmul(bits32 y)(bits32 x)=bits32(fp32_mul x y).
Proof. intros;rewrite neon_mul_qcp by (try rewrite qs8_fp32_mul_comm;assumption).
 rewrite qs8_fp32_mul_comm;reflexivity. Qed.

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

Lemma mul_rel_lane : forall A B R j x y,
  0<=j<4 -> lane j A=bits32 x -> lane j B=bits32 y ->
  isnan(bits32 x)=false -> isnan(bits32 y)=false ->
  isnan(bits32(fp32_mul x y))=false -> n_vmulq_f32_rel A B R ->
  lane j R=bits32(fp32_mul x y).
Proof.
  intros A B R j x y Hj HA HB Hx Hy Hp HR.
  apply n_vmulq_f32_rel_iff in HR. destruct HR as [HR|HR];subst R;
  unfold lane at 1;unfold n_vmulq_f32,map2;rewrite Znth_ngen by lia;
  rewrite HA,HB;[apply neon_mul_qcp|apply neon_mul_swap_qcp];assumption.
Qed.

Lemma neon_lrelu_result_lane : forall W c R j,
  0 <= j < 4 -> j < Zlength W ->
  isnan (bits32 (Znth j W (of32 0))) = false ->
  isnan (bits32 c) = false ->
  isnan (bits32 (fp32_mul (Znth j W (of32 0)) c)) = false ->
  n_vmulq_f32_rel (n_vld1q_f32 W) (n_vdupq_n_f32 c) R ->
  of32 (lane j (n_vbslq_f32
    (n_vcltq_s32 (n_vreinterpretq_s32_f32 (n_vld1q_f32 W)) (n_vmovq_n_s32 0))
    R (n_vld1q_f32 W))) = lrelu_lane c (Znth j W (of32 0)).
Proof.
  intros W c R j Hj HW Hx Hc Hp HR.
  assert (HX: lane j (n_vld1q_f32 W)=bits32 (Znth j W (of32 0))).
  { unfold lane, n_vld1q_f32. rewrite Znth_ngen by lia. reflexivity. }
  assert (HC: lane j (n_vdupq_n_f32 c)=bits32 c).
  { unfold lane, n_vdupq_n_f32, rep. rewrite Znth_ngen by lia. reflexivity. }
  pose proof (mul_rel_lane _ _ _ _ _ _ Hj HX HC Hx Hc Hp HR) as HM.
  rewrite load_reinterpret.
  unfold n_vbslq_f32, map3, lane at 1.
  rewrite Znth_ngen by lia.
  unfold n_vcltq_s32, map2, lane at 1.
  rewrite Znth_ngen by lia.
  assert (HZ: lane j (n_vmovq_n_s32 0)=0).
  { unfold lane, n_vmovq_n_s32, rep. rewrite Znth_ngen by lia. reflexivity. }
  rewrite HZ, HX, HM.
  rewrite neon_signed_mask by apply NeonLib.bits32_range.
  unfold lrelu_lane. rewrite rv_mul_qcp by exact Hp.
  set (x := Znth j W (NeonLib.of32 0)) in *.
  change (NeonLib.of32
    (nl_bsl32 (if sign32 (NeonLib.bits32 x) then 4294967295 else 0)
      (NeonLib.bits32 (fp32_mul x c)) (NeonLib.bits32 x)) =
    NeonLib.of32 (if sign32 (NeonLib.bits32 x)
      then NeonLib.bits32 (fp32_mul x c) else NeonLib.bits32 x)).
  destruct (sign32 (NeonLib.bits32 x));
    [rewrite bsl_ones | rewrite bsl_zero]; try apply NeonLib.bits32_range; reflexivity.
Qed.

Definition neon_lrelu_bits (c:fp32) (W:list fp32) (R:list Z) :=
  n_vbslq_f32
    (n_vcltq_s32 (n_vreinterpretq_s32_f32 (n_vld1q_f32 W)) (n_vmovq_n_s32 0))
    R (n_vld1q_f32 W).

Lemma neon_lrelu_prefix : forall W c R r,
  0 <= r <= 4 -> r <= Zlength W ->
  isnan (bits32 c) = false ->
  (forall j, 0 <= j < r ->
    isnan (bits32 (Znth j W (of32 0))) = false /\
    isnan (bits32 (fp32_mul (Znth j W (of32 0)) c)) = false) ->
  n_vmulq_f32_rel (n_vld1q_f32 W) (n_vdupq_n_f32 c) R ->
  vgen r (fun j => of32 (lane j (neon_lrelu_bits c W R))) =
  lrelu_values c (sublist 0 r W).
Proof.
  intros W c R r Hr HW Hc Hinputs HR.
  apply (proj2 (list_eq_ext _ _ (of32 0))). split.
  - rewrite Zlength_vgen by lia. rewrite lrelu_values_length, Zlength_sublist; lia.
  - intros j Hj. rewrite Zlength_vgen in Hj by lia.
    rewrite Znth_vgen by lia. unfold lrelu_values.
    rewrite map_nth_fp by (rewrite Zlength_sublist; lia).
    rewrite Znth_sublist by lia. replace (j+0) with j by lia.
    destruct (Hinputs j Hj) as [Hx Hp].
    apply neon_lrelu_result_lane; try assumption; lia.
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
