Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import VcvtLanes.NeonLanes VcvtLanes.NeonModel VcvtLanes.NeonAuto VcvtLanes.VcHeap VcvtLanes.NeonHeap.
Local Open Scope sac.
From vcvt_neon_arrays Require Import vcvt_neon_arrays_strategy_goal.
From vcvt_neon_arrays Require Import vcvt_neon_arrays_strategy_proof.
Require Import VcvtNeon.kernel_goal.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_safety_wit_21 : xnn_qs8_f32_vcvt_ukernel__neon_u32_safety_wit_21.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_safety_wit_21; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_safety_wit_53 : xnn_qs8_f32_vcvt_ukernel__neon_u32_safety_wit_53.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_safety_wit_53; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_safety_wit_85 : xnn_qs8_f32_vcvt_ukernel__neon_u32_safety_wit_85.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_safety_wit_85; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_entail_wit_5 : xnn_qs8_f32_vcvt_ukernel__neon_u32_entail_wit_5.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_entail_wit_5; intros; pre_process; subst; assert (batch_pre - k_2 = 1 \/ batch_pre - k_2 = 2 \/ batch_pre - k_2 = 3 \/ batch_pre - k_2 = 4 \/ batch_pre - k_2 = 5 \/ batch_pre - k_2 = 6 \/ batch_pre - k_2 = 7) as Hc by (simpl in *; lia); destruct Hc as [E|[E|[E|[E|[E|[E|E]]]]]]; [ (apply orp_l; apply orp_l; apply orp_l; apply orp_l; apply orp_l; apply orp_l; Exists L_2 k_2; entailer!; first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]) | (apply orp_l; apply orp_l; apply orp_l; apply orp_l; apply orp_l; apply orp_r; Exists L_2 k_2; entailer!; first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]) | (apply orp_l; apply orp_l; apply orp_l; apply orp_l; apply orp_r; Exists L_2 k_2; entailer!; first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]) | (apply orp_l; apply orp_l; apply orp_l; apply orp_r; Exists L_2 k_2; entailer!; first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]) | (apply orp_l; apply orp_l; apply orp_r; Exists L_2 k_2; entailer!; first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]) | (apply orp_l; apply orp_r; Exists L_2 k_2; entailer!; first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]) | (apply orp_r; Exists L_2 k_2; entailer!; first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]) ].
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_entail_wit_10_4 : xnn_qs8_f32_vcvt_ukernel__neon_u32_entail_wit_10_4.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_entail_wit_10_4; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_9_pure : xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_9_pure.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_9_pure; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_37 : xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_37.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_37; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_69 : xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_69.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_69; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_95_pure : xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_95_pure.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_95_pure; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_120 : xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_120.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_120, xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_120_aux; intros _; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_136 : xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_136.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_136, xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_136_aux; intros _; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_165 : xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_165.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_165; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_197 : xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_197.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_197; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_229 : xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_229.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_229; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_257 : xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_257.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_257; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_285 : xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_285.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__neon_u32_partial_solve_wit_285; vc_auto.
Qed.
