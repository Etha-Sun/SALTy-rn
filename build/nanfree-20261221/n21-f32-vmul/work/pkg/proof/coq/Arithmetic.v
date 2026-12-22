From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C21 Require Import Model Numeric.
Import ListNotations.
Local Open Scope Z_scope.
(* The NEON multiply of two raw lanes is nan_eqv to the RVV multiply, with either operand order. *)
Lemma nl_mul_range : forall x y,
 0 <= x < 4294967296 -> 0 <= y < 4294967296 -> 0 <= nl_fmul x y < 4294967296.
Proof.
 intros x y Hx Hy. unfold nl_fmul, nl_fbin, nl_procnan.
 destruct (issnan x); [apply quiet_range;assumption|].
 destruct (issnan y); [apply quiet_range;assumption|].
 destruct (isnan x); [assumption|]. destruct (isnan y); [assumption|].
 destruct (isnan (bits32 (fp32_mul (of32 x) (of32 y)))) ; [unfold DEFNAN;lia|apply bits32_range].
Qed.
Lemma nl_rv_mul : forall x y,
 0 <= x < 4294967296 -> 0 <= y < 4294967296 -> nan_eqv (nl_fmul x y) (rv_fmul x y).
Proof.
 intros x y Hx Hy. eapply nan_eqv_trans; [apply neon_mul_qcp;assumption|].
 pose proof (fp32_mul_nan_eqv (of32 x) (of32 y)) as H.
 rewrite !bits32_of32 in H by assumption. exact H.
Qed.
Lemma nl_rv_mul_swap : forall x y,
 0 <= x < 4294967296 -> 0 <= y < 4294967296 -> nan_eqv (nl_fmul y x) (rv_fmul x y).
Proof.
 intros x y Hx Hy. eapply nan_eqv_trans; [apply neon_mul_qcp;assumption|].
 rewrite fp32_mul_comm.
 pose proof (fp32_mul_nan_eqv (of32 x) (of32 y)) as H.
 rewrite !bits32_of32 in H by assumption. exact H.
Qed.
Lemma neon_mul_lane : forall k X Y A B R j,
 0<=k -> k+4<=Zlength X -> k+4<=Zlength Y -> 0<=j<4 ->
 n_vld1q_f32_mix_rel k (some_all X) A ->
 n_vld1q_f32_mix_rel k (some_all Y) B ->
 n_vmulq_f32_rel A B R ->
 nan_eqv (bits32 (of32 (lane j R)))
 (rv_fmul (bits32 (Znth (k+j) X (of32 0))) (bits32 (Znth (k+j) Y (of32 0)))).
Proof.
 intros k X Y A B R j Hk HX HY Hj HA HB HR.
 apply ld1q_f32_mix_implies_old in HA; try lia.
 apply ld1q_f32_mix_implies_old in HB; try lia.
 subst A B. apply n_vmulq_f32_rel_iff in HR.
 destruct HR as [HR|HR];subst R;
 unfold n_vmulq_f32,map2,lane,n_vld1q_f32,win_get;
 repeat rewrite Znth_ngen by lia;
 repeat rewrite Znth_sublist by lia.
 all: rewrite bits32_of32 by (apply nl_mul_range; apply bits32_range).
 all: replace (j+k) with (k+j) by lia.
 - apply nl_rv_mul; apply bits32_range.
 - apply nl_rv_mul_swap; apply bits32_range.
Qed.
Print Assumptions neon_mul_lane.
