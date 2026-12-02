From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C03Bridge Require Import DomainAudit RepairBridge ClampBridge FmaBridge RvvAccBridge ClampObsBridge.
From C03Gemm Require Import GemmModel.
From C03Gemm Require Import OutputLogic.
Import ListNotations.
Local Open Scope Z_scope.
Definition valid_vec (count:Z) (V:list Z) := forall j,0<=j<count ->0<=lane j V<4294967296.
Definition acc_vec (n k d col:Z) (A W:list fp32) (V:list Z) :=
 Zlength V=4 /\ valid_vec 4 V /\ forall j,0<=j<4 -> col+j<n ->
 observed_bits (lane j V) (acc d k (col+j) A W).
Definition result_vec (count n k col:Z) (A W:list fp32) (V:list Z) (lo hi:fp32) :=
 Zlength V=count /\ valid_vec count V /\ forall j,0<=j<count -> col+j<n ->
 observed_bits (lane j V) (result k (col+j) A W lo hi).
Definition broadcast (X:list Z) (x:Z) := Zlength X=4 /\ forall j,0<=j<4 ->lane j X=x.
Definition weights_vec (n k d col:Z) (W:list fp32) (Y:list Z) :=
 Zlength Y=4 /\ valid_vec 4 Y /\ forall j,0<=j<4 ->col+j<n ->lane j Y=wbits W k (col+j) d.
Lemma vfma_valid_vec : forall C X Y R,
 valid_vec 4 C -> valid_vec 4 X -> valid_vec 4 Y -> n_vfmaq_f32_rel C X Y R -> valid_vec 4 R.
Proof.
 intros C X Y R HC HX HY Rel j Hj.
 exact (proj1 (vfma_rel_one_lane C X Y R j (lane j C) (lane j X) (lane j Y)
 Hj Rel (HC j Hj) (HC j Hj) (HX j Hj) (HY j Hj) (or_introl eq_refl) eq_refl eq_refl)).
Qed.
Theorem vfma_acc_vec : forall n k d col A W C X Y R,
 0<=d -> acc_vec n k d col A W C -> broadcast X (ibits A d) ->
 weights_vec n k d col W Y -> n_vfmaq_f32_rel C X Y R -> acc_vec n k (d+1) col A W R.
Proof.
 intros n k d col A W C X Y R Hd [HC [CR CO]] [HX XB] [HY [YR YB]] Rel.
 assert (XR:valid_vec 4 X) by (intros j Hj;rewrite (XB j Hj);apply ibits_range).
 pose proof Rel as Len. apply n_vfmaq_f32_rel_iff in Len. destruct Len as [Len _].
 split; [exact Len|]. split; [exact (vfma_valid_vec C X Y R CR XR YR Rel)|].
 intros j Hj Act. rewrite acc_succ by assumption.
 exact (proj2 (vfma_rel_one_lane C X Y R j (acc d k (col+j) A W) (ibits A d) (wbits W k (col+j) d)
 Hj Rel (CR j Hj) (acc_range d k (col+j) A W) (ibits_range A d) (wbits_range W k (col+j) d)
 (CO j Hj Act) (XB j Hj) (YB j Hj Act))).
Qed.
Theorem bias_acc_vec : forall n k col A W V,
 Zlength V=4 -> valid_vec 4 V ->
 (forall j,0<=j<4 ->col+j<n ->lane j V=NeonLib.bits32 (Znth (bias_index k (col+j)) W (NeonLib.of32 0))) ->
 acc_vec n k 0 col A W V.
Proof.
 intros n k col A W V HL HR HB. split; [assumption|]. split; [assumption|].
 intros j Hj Act. rewrite acc_zero,HB by assumption. left;reflexivity.
Qed.
Definition clamped_vec (V:list Z) (lo hi:fp32) :=
 n_vmaxq_f32 (n_vminq_f32 V (n_vdupq_n_f32 hi)) (n_vdupq_n_f32 lo).
Lemma clamped_lane : forall V lo hi j,0<=j<4 ->
 lane j (clamped_vec V lo hi)=NeonLib.nl_fmax (NeonLib.nl_fmin (lane j V) (NeonLib.bits32 hi)) (NeonLib.bits32 lo).
Proof.
 intros. unfold clamped_vec,n_vmaxq_f32,n_vminq_f32,map2,n_vdupq_n_f32,rep,lane.
 rewrite !Znth_ngen by assumption. reflexivity.
Qed.
Theorem clamp_result_vec : forall n k col A W V lo hi,
 acc_vec n k k col A W V -> result_vec 4 n k col A W (clamped_vec V lo hi) lo hi.
Proof.
 intros n k col A W V lo hi [HL [HR HO]]. split.
 - unfold clamped_vec,n_vmaxq_f32,map2. apply Zlength_ngen;lia.
 - split.
   + intros j Hj. rewrite clamped_lane by assumption. apply neon_max_range;
       [apply neon_min_range;[apply HR;assumption|apply NeonLib.bits32_range]|apply NeonLib.bits32_range].
   + intros j Hj Act. rewrite clamped_lane by assumption. apply result_neon_clamp;[apply HR;assumption|apply HO;assumption].
Qed.
Theorem store4_window : forall n k col A W V lo hi,
 col+4<=n -> result_vec 4 n k col A W V lo hi ->
 window_good k col 4 A W (n_vst1q_f32 V) lo hi.
Proof.
 intros n k col A W V lo hi Bound [HL [HR HO]]. split.
 - unfold n_vst1q_f32. apply Zlength_ngen;lia.
 - intros j Hj.
   change (observed_bits (NeonLib.bits32 (Znth j (n_vst1q_f32 V) (NeonLib.of32 0))) (result k (col+j) A W lo hi)).
   unfold n_vst1q_f32. rewrite Znth_ngen by assumption. rewrite NeonLib.bits32_of32 by (apply HR;assumption).
   apply HO;lia.
Qed.
Set Printing All.
Print Assumptions vfma_valid_vec.
Print Assumptions vfma_acc_vec.
Print Assumptions bias_acc_vec.
Print Assumptions clamped_lane.
Print Assumptions clamp_result_vec.
Print Assumptions store4_window.

Lemma low_lane : forall V j,0<=j<2 ->lane j (n_vget_low_f32 V)=lane j V.
Proof. intros. unfold lane,n_vget_low_f32. rewrite Znth_ngen by assumption. reflexivity. Qed.
Lemma high_lane : forall V j,0<=j<2 ->lane j (n_vget_high_f32 V)=lane (j+2) V.
Proof. intros. unfold lane,n_vget_high_f32. rewrite Znth_ngen by assumption. reflexivity. Qed.
Theorem low_result_vec : forall n k col A W V lo hi,
 result_vec 4 n k col A W V lo hi -> result_vec 2 n k col A W (n_vget_low_f32 V) lo hi.
Proof.
 intros n k col A W V lo hi [HL [HR HO]]. split.
 - unfold n_vget_low_f32. apply Zlength_ngen;lia.
 - split.
   + intros j Hj. rewrite low_lane by assumption. apply HR;lia.
   + intros j Hj Act. rewrite low_lane by assumption. apply HO;lia.
Qed.
Theorem high_result_vec : forall n k col A W V lo hi,
 result_vec 4 n k col A W V lo hi -> result_vec 2 n k (col+2) A W (n_vget_high_f32 V) lo hi.
Proof.
 intros n k col A W V lo hi [HL [HR HO]]. split.
 - unfold n_vget_high_f32. apply Zlength_ngen;lia.
 - split.
   + intros j Hj. rewrite high_lane by assumption. apply HR;lia.
   + intros j Hj Act. rewrite high_lane by assumption.
     replace (col+2+j) with (col+(j+2)) by ring. apply HO;lia.
Qed.
Theorem store2_window : forall n k col A W V lo hi,
 col+2<=n -> result_vec 2 n k col A W V lo hi ->
 window_good k col 2 A W (n_vst1_f32 V) lo hi.
Proof.
 intros n k col A W V lo hi Bound [HL [HR HO]]. split.
 - unfold n_vst1_f32. apply Zlength_ngen;lia.
 - intros j Hj.
   change (observed_bits (NeonLib.bits32 (Znth j (n_vst1_f32 V) (NeonLib.of32 0))) (result k (col+j) A W lo hi)).
   unfold n_vst1_f32. rewrite Znth_ngen by assumption. rewrite NeonLib.bits32_of32 by (apply HR;assumption).
   apply HO;lia.
Qed.
Theorem store1_window : forall n k col A W V lo hi,
 col+1<=n -> result_vec 2 n k col A W V lo hi ->
 window_good k col 1 A W (n_vst1_lane_f32 V 0) lo hi.
Proof.
 intros n k col A W V lo hi Bound [HL [HR HO]]. split;[reflexivity|].
 intros j Hj. assert (j=0) by lia. subst j. replace (col+0) with col by ring.
 change (observed_bits (NeonLib.bits32 (NeonLib.of32 (lane 0 V))) (result k col A W lo hi)).
 rewrite NeonLib.bits32_of32 by (apply HR;lia). specialize (HO 0 ltac:(lia) ltac:(lia)).
 now replace (col+0) with col in HO by ring.
Qed.
Print Assumptions low_result_vec.
Print Assumptions high_result_vec.
Print Assumptions store2_window.
Print Assumptions store1_window.
