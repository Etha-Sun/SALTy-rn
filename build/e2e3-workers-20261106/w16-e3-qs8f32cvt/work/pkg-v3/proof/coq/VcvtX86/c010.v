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
Require Import VcvtLanes.AvxLanes VcvtLanes.X86Model VcvtLanes.X86Auto VcvtLanes.VcHeap VcvtLanes.X86Heap.
Local Open Scope sac.
From vcvt_x86_arrays Require Import vcvt_x86_arrays_strategy_goal.
From vcvt_x86_arrays Require Import vcvt_x86_arrays_strategy_proof.
Require Import VcvtX86.kernel_goal.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_11 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_11.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_11; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_43 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_43.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_43; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_75 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_75.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_75; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_5 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_5.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_5; intros; pre_process; subst; assert (batch_pre - k_2 = 1 \/ batch_pre - k_2 = 2 \/ batch_pre - k_2 = 3 \/ batch_pre - k_2 = 4 \/ batch_pre - k_2 = 5 \/ batch_pre - k_2 = 6 \/ batch_pre - k_2 = 7) as Hc by (simpl in *; lia); destruct Hc as [E|[E|[E|[E|[E|[E|E]]]]]]; [ (apply orp_l; apply orp_l; apply orp_l; apply orp_l; apply orp_l; apply orp_l; Exists L_2 k_2; entailer!; first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]) | (apply orp_l; apply orp_l; apply orp_l; apply orp_l; apply orp_l; apply orp_r; Exists L_2 k_2; entailer!; first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]) | (apply orp_l; apply orp_l; apply orp_l; apply orp_l; apply orp_r; Exists L_2 k_2; entailer!; first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]) | (apply orp_l; apply orp_l; apply orp_l; apply orp_r; Exists L_2 k_2; entailer!; first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]) | (apply orp_l; apply orp_l; apply orp_r; Exists L_2 k_2; entailer!; first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]) | (apply orp_l; apply orp_r; Exists L_2 k_2; entailer!; first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]) | (apply orp_r; Exists L_2 k_2; entailer!; first [ (simpl in *; lia) | (rewrite E; reflexivity) | (simpl in *; rewrite E; reflexivity) ]) ].
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_10_4 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_10_4.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_10_4; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_9_pure : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_9_pure.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_9_pure; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_33 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_33.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_33, xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_33_aux; intros _; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_49 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_49.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_49, xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_49_aux; intros _; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_79 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_79.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_79; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_106_pure : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_106_pure.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_106_pure; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_128_pure : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_128_pure.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_128_pure; vc_auto.
Qed.
