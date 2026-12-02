(* Pointwise clamp observation using the pinned vector functions. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C04Spec Require Import Model.
From C04Actual Require Import FmaFacts LaneFacts InitialFacts RegisterObservation ClampFacts.
Local Open Scope Z_scope.
Definition clamp_reg X lo hi := n_vminq_f32 (n_vmaxq_f32 X (n_vmovq_n_f32 lo)) (n_vmovq_n_f32 hi).
Lemma clamp_reg_lane : forall X lo hi j,0<=j<4 ->
 lane j (clamp_reg X lo hi)=nl_fmin (nl_fmax (lane j X) (bits32 lo)) (bits32 hi).
Proof.
 intros;unfold clamp_reg,n_vminq_f32,n_vmaxq_f32,map2,lane,n_vmovq_n_f32,rep.
 repeat rewrite Znth_ngen by lia;reflexivity.
Qed.
Lemma clamp_reg_observes : forall X f lo hi,
 reg_observes X f ->
 reg_observes (clamp_reg X lo hi) (fun j=>nl_fmin (nl_fmax (f j) (bits32 lo)) (bits32 hi)).
Proof.
 intros X f lo hi [HX [HO HF]];split;[|split];intros j Hj.
 - rewrite clamp_reg_lane by assumption;apply min_range;[apply max_range;[apply HX;assumption|apply bits32_range]|apply bits32_range].
 - rewrite clamp_reg_lane by assumption;apply clamp_related;try (apply bits32_range);auto.
 - apply min_range;[apply max_range;[apply HF;assumption|apply bits32_range]|apply bits32_range].
Qed.
Lemma related_of_bits : forall a b,
 0<=a<4294967296 -> 0<=b<4294967296 -> bits_related a b ->
 fp_related (fp32_of_bits a) (fp32_of_bits b).
Proof.
 intros a b Ha Hb [HE|[HNa HNb]].
 - subst;apply fp_related_refl.
 - right;split;apply nan_of32;lia||assumption.
Qed.
Lemma observed_lane_of_bits : forall X f j,
 reg_observes X f -> 0<=j<4 -> fp_related (of32 (lane j X)) (of32 (f j)).
Proof. intros X f j [HX [HO HF]] Hj;apply related_of_bits;auto. Qed.
Print Assumptions clamp_reg_lane.
Print Assumptions clamp_reg_observes.
Print Assumptions related_of_bits.
Print Assumptions observed_lane_of_bits.
Lemma observed_pair : forall X Y f g lo hi j,
 reg_observes X f -> reg_observes Y g -> 0<=j<4 ->
 Forall2 fp_related
 (of32 (lane j (clamp_reg X lo hi)) :: of32 (lane j (clamp_reg Y lo hi)) :: nil)
 (of32 (nl_fmin (nl_fmax (f j) (bits32 lo)) (bits32 hi)) ::
 of32 (nl_fmin (nl_fmax (g j) (bits32 lo)) (bits32 hi)) :: nil).
Proof.
 intros X Y f g lo hi j HX HY Hj.
 pose proof (observed_lane_of_bits (clamp_reg X lo hi) (fun i=>nl_fmin (nl_fmax (f i) (bits32 lo)) (bits32 hi)) j (clamp_reg_observes X f lo hi HX) Hj) as H1.
 pose proof (observed_lane_of_bits (clamp_reg Y lo hi) (fun i=>nl_fmin (nl_fmax (g i) (bits32 lo)) (bits32 hi)) j (clamp_reg_observes Y g lo hi HY) Hj) as H2.
 constructor;[exact H1|constructor;[exact H2|constructor]].
Qed.
Print Assumptions observed_pair.
