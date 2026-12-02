From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C27 Require Import Model Numeric.
Import ListNotations.
Local Open Scope Z_scope.

Lemma loaded_reinterpret : forall idx S V,
  n_vld1q_f32_mix_rel idx S V -> n_vreinterpretq_s32_f32 V = V.
Proof.
  intros idx S V H. unfold n_vld1q_f32_mix_rel, relb_ld1q_mix in H.
  apply andb_true_iff in H. destruct H as [HL HR].
  apply Z.eqb_eq in HL. rewrite NeonLibFacts.forall_lanes_iff in HR.
  apply regcast_same; [lia | exact HL |].
  apply Forall_forall. intros x Hx.
  apply In_nth with (d:=0) in Hx. destruct Hx as [i [Hi HE]].
  specialize (HR (Z.of_nat i) ltac:(rewrite Zlength_correct in HL; lia)).
  unfold lane, Znth in HR. rewrite Nat2Z.id, HE in HR.
  repeat rewrite andb_true_iff in HR.
  destruct HR as [[Ha Hb] _]. apply Z.leb_le in Ha. apply Z.ltb_lt in Hb.
  change (0 <= x < 4294967296). lia.
Qed.

Definition neon_loaded_bits (c:fp32) (V R:list Z) :=
  n_vbslq_f32 (n_vcltq_s32 (n_vreinterpretq_s32_f32 V) (n_vmovq_n_s32 0)) R V.

Lemma neon_loaded_lane : forall idx S V c R j x,
  0 <= j < 4 -> n_vld1q_f32_mix_rel idx S V -> lane j V = bits32 x ->
  isnan (bits32 x) = false -> isnan (bits32 c) = false ->
  isnan (bits32 (fp32_mul x c)) = false -> n_vmulq_f32_rel V (n_vdupq_n_f32 c) R ->
  of32 (lane j (neon_loaded_bits c V R)) = lrelu_lane c x.
Proof.
  intros idx S V c R j x Hj HL HX Hx Hc Hp HR.
  assert (HC: lane j (n_vdupq_n_f32 c)=bits32 c).
  { unfold lane, n_vdupq_n_f32, rep. rewrite Znth_ngen by lia. reflexivity. }
  pose proof (mul_rel_lane _ _ _ _ _ _ Hj HX HC Hx Hc Hp HR) as HM.
  unfold neon_loaded_bits. rewrite (loaded_reinterpret idx S V HL).
  unfold n_vbslq_f32, map3, lane at 1. rewrite Znth_ngen by lia.
  unfold n_vcltq_s32, map2, lane at 1. rewrite Znth_ngen by lia.
  assert (HZ: lane j (n_vmovq_n_s32 0)=0).
  { unfold lane, n_vmovq_n_s32, rep. rewrite Znth_ngen by lia. reflexivity. }
  rewrite HZ, HX, HM. rewrite neon_signed_mask by apply NeonLib.bits32_range.
  unfold lrelu_lane. rewrite rv_mul_qcp by exact Hp.
  change (NeonLib.of32
    (nl_bsl32 (if sign32 (NeonLib.bits32 x) then 4294967295 else 0)
      (NeonLib.bits32 (fp32_mul x c)) (NeonLib.bits32 x)) =
    NeonLib.of32 (if sign32 (NeonLib.bits32 x)
      then NeonLib.bits32 (fp32_mul x c) else NeonLib.bits32 x)).
  destruct (sign32 (NeonLib.bits32 x));
    [rewrite bsl_ones | rewrite bsl_zero]; try apply NeonLib.bits32_range; reflexivity.
Qed.

Lemma neon_loaded_prefix : forall n X idx r c V R,
  0 <= idx -> 0 <= r <= 4 -> idx+r <= n -> lrelu_ok n c X ->
  n_vld1q_f32_mix_rel idx (some_pre X 3) V -> n_vmulq_f32_rel V (n_vdupq_n_f32 c) R ->
  vgen r (fun j => of32 (lane j (neon_loaded_bits c V R))) =
  lrelu_values c (sublist idx (idx+r) X).
Proof.
  intros n X idx r c V R Hi Hr Hin Hok HL HM.
  destruct Hok as [HX [HC HD]].
  apply (proj2 (list_eq_ext _ _ (of32 0))). split.
  - rewrite Zlength_vgen by lia. rewrite lrelu_values_length, Zlength_sublist; lia.
  - intros j Hj. rewrite Zlength_vgen in Hj by lia.
    rewrite Znth_vgen by lia. unfold lrelu_values.
    rewrite map_nth_fp by (rewrite Zlength_sublist; lia).
    rewrite Znth_sublist by lia.
    destruct (HD (idx+j) ltac:(lia)) as [Hx Hp].
    apply (neon_loaded_lane idx (some_pre X 3) V c R j (Znth (j+idx) X (of32 0)));
      try assumption; try lia.
    + apply (ld1q_f32_mix_lane idx (some_pre X 3) V j (Znth (j+idx) X (of32 0))); try assumption; try lia.
      rewrite (Znth_some_pre X 3 (Zlength X) (idx+j) (of32 0)) by lia.
      assert (E : (idx+j <? Zlength X) = true) by (apply Z.ltb_lt; lia). rewrite E. replace (idx+j) with (j+idx) by lia. reflexivity.
    + rewrite nan_tests_same by (exact (proj1 (RvvModel.bits32_range (Znth (j+idx) X (of32 0))))).
      replace (j+idx) with (idx+j) by lia. exact Hx.
    + rewrite nan_tests_same by (exact (proj1 (RvvModel.bits32_range c))). exact HC.
    + rewrite nan_tests_same by (exact (proj1 (RvvModel.bits32_range (fp32_mul (Znth (j+idx) X (of32 0)) c)))).
      replace (j+idx) with (idx+j) by lia. exact Hp.
Qed.

Lemma neon_store_low2 : forall V,
  n_vst1_f32 (n_vget_low_f32 V) = vgen 2 (fun j => of32 (lane j V)).
Proof.
  intros V. unfold n_vst1_f32, n_vget_low_f32.
  apply ngen_ext. intros j Hj. unfold lane at 1. rewrite Znth_ngen by lia. reflexivity.
Qed.

Lemma neon_store_low1 : forall V,
  n_vst1_lane_f32 (n_vget_low_f32 V) 0 = vgen 1 (fun j => of32 (lane j V)).
Proof.
  intros V. unfold n_vst1_lane_f32, n_vget_low_f32, lane at 1.
  rewrite Znth_ngen by lia. reflexivity.
Qed.

Lemma neon_store_high1 : forall V,
  n_vst1_lane_f32 (n_vget_high_f32 V) 0 = [of32 (lane 2 V)].
Proof.
  intros V. unfold n_vst1_lane_f32, n_vget_high_f32, lane at 1.
  rewrite Znth_ngen by lia. reflexivity.
Qed.

Lemma neon_store_three : forall V,
  n_vst1_f32 (n_vget_low_f32 V) ++ n_vst1_lane_f32 (n_vget_high_f32 V) 0 =
  vgen 3 (fun j => of32 (lane j V)).
Proof. intros. rewrite neon_store_low2, neon_store_high1. reflexivity. Qed.

Lemma neon_store_four : forall n X idx c V R,
  0 <= idx -> idx+4 <= n -> lrelu_ok n c X ->
  n_vld1q_f32_mix_rel idx (some_pre X 3) V -> n_vmulq_f32_rel V (n_vdupq_n_f32 c) R ->
  n_vst1q_f32 (neon_loaded_bits c V R) = lrelu_values c (sublist idx (idx+4) X).
Proof.
  intros. change (vgen 4 (fun j => of32 (lane j (neon_loaded_bits c V R))) = lrelu_values c (sublist idx (idx+4) X)).
  apply (neon_loaded_prefix n); assumption || lia.
Qed.
