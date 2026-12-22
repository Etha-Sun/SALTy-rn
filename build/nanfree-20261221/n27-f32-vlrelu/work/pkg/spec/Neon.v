From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From VektoRvv Require Import RvvNan.
From C27 Require Import Model Numeric Observation.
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
  n_vmulq_f32_rel V (n_vdupq_n_f32 c) R ->
  nan_eqv (bits32 (of32 (lane j (neon_loaded_bits c V R)))) (bits32 (lrelu_lane c x)).
Proof.
  intros idx S V c R j x Hj HL HX HR.
  assert (HC: lane j (n_vdupq_n_f32 c)=bits32 c).
  { unfold lane, n_vdupq_n_f32, rep. rewrite Znth_ngen by lia. reflexivity. }
  destruct (lane_mul_nan _ _ _ _ _ _ Hj HX HC HR) as [Hrng Hn].
  unfold neon_loaded_bits. rewrite (loaded_reinterpret idx S V HL).
  unfold n_vbslq_f32, map3, lane at 1. rewrite Znth_ngen by lia.
  unfold n_vcltq_s32, map2, lane at 1. rewrite Znth_ngen by lia.
  assert (HZ: lane j (n_vmovq_n_s32 0)=0).
  { unfold lane, n_vmovq_n_s32, rep. rewrite Znth_ngen by lia. reflexivity. }
  rewrite HZ, HX. rewrite neon_signed_mask by apply NeonLib.bits32_range.
  unfold lrelu_lane.
  change (lane j R) with (Znth j R 0) in *.
  destruct (sign32 (RvvModel.bits32 x)).
  - rewrite bsl_ones by exact Hrng.
    rewrite !bits32_of32 by (try exact Hrng; unfold rv_fmul; apply RvvModel.bits32_range).
    exact Hn.
  - rewrite bsl_zero by apply RvvModel.bits32_range.
    rewrite !bits32_of32 by apply RvvModel.bits32_range.
    left. reflexivity.
Qed.

Definition neon_out (r : Z) (c : fp32) (V R : list Z) : list fp32 :=
  vgen r (fun j => of32 (lane j (neon_loaded_bits c V R))).

Lemma neon_loaded_related_ext : forall n X idx r c V R L,
  0 <= idx -> 0 <= r <= 4 -> idx+r <= n -> Zlength X = n ->
  lrelu_related idx c X L ->
  n_vld1q_f32_mix_rel idx (some_pre X 3) V -> n_vmulq_f32_rel V (n_vdupq_n_f32 c) R ->
  lrelu_related (idx+r) c X (L ++ neon_out r c V R).
Proof.
  intros n X idx r c V R L Hi Hr Hin HX [HL HP] HV HM.
  unfold neon_out.
  split.
  - rewrite Zlength_app, Zlength_vgen by lia. lia.
  - intros i Hi'. destruct (Z_lt_dec i idx).
    + rewrite app_Znth1 by lia. apply HP. lia.
    + rewrite app_Znth2 by lia. rewrite HL.
      rewrite Znth_vgen by lia.
      replace i with (idx+(i-idx)) at 2 by lia.
      eapply neon_loaded_lane with (idx:=idx) (S:=some_pre X 3); try eassumption; try lia.
      apply (ld1q_f32_mix_lane idx (some_pre X 3) V (i-idx) (Znth (idx+(i-idx)) X (of32 0))); try assumption; try lia.
      rewrite (Znth_some_pre X 3 (Zlength X) (idx+(i-idx)) (of32 0)) by lia.
      assert (E : (idx+(i-idx) <? Zlength X) = true) by (apply Z.ltb_lt; lia). rewrite E. reflexivity.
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

Lemma neon_store_low2_out : forall c V R,
  n_vst1_f32 (n_vget_low_f32 (neon_loaded_bits c V R)) = neon_out 2 c V R.
Proof. intros. apply neon_store_low2. Qed.
Lemma neon_store_low1_out : forall c V R,
  n_vst1_lane_f32 (n_vget_low_f32 (neon_loaded_bits c V R)) 0 = neon_out 1 c V R.
Proof. intros. apply neon_store_low1. Qed.
Lemma neon_store_three_out : forall c V R,
  n_vst1_f32 (n_vget_low_f32 (neon_loaded_bits c V R)) ++
  n_vst1_lane_f32 (n_vget_high_f32 (neon_loaded_bits c V R)) 0 = neon_out 3 c V R.
Proof. intros. apply neon_store_three. Qed.
Lemma neon_store_four_out : forall c V R,
  n_vst1q_f32 (neon_loaded_bits c V R) = neon_out 4 c V R.
Proof. intros. reflexivity. Qed.

Lemma neon_store_four : forall n X idx c V R L,
  0 <= idx -> idx+4 <= n -> Zlength X = n -> lrelu_related idx c X L ->
  n_vld1q_f32_mix_rel idx (some_pre X 3) V -> n_vmulq_f32_rel V (n_vdupq_n_f32 c) R ->
  lrelu_related (idx+4) c X (L ++ n_vst1q_f32 (neon_loaded_bits c V R)).
Proof.
  intros. rewrite neon_store_four_out.
  apply (neon_loaded_related_ext n); assumption || lia.
Qed.

(* Both NEON stores and the RVV list are related lane by lane in the observation of the spec. *)
Lemma lrelu_related_outputs : forall n c X L,
  Zlength X = n -> 0 <= n -> lrelu_related n c X L ->
  outputs_related n L (lrelu_values c (sublist 0 n X)).
Proof.
  intros n c X L HX Hn [HL HP]. split; [exact HL|]. split.
  - rewrite lrelu_values_length, Zlength_sublist; lia.
  - intros j Hj. apply nan_eqv_observed. eapply nan_eqv_trans; [apply (HP j Hj)|].
    unfold lrelu_values. rewrite map_nth_fp by (rewrite Zlength_sublist; lia).
    rewrite Znth_sublist by lia. replace (j+0) with j by lia.
    apply nan_eqv_refl.
Qed.
