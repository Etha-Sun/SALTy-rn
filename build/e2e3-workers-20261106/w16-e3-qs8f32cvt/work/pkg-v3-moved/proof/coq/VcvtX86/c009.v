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

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_10 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_10.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_10; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_42 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_42.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_42; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_74 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_74.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_74; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_4 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_4.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_4; left; intros; pre_process; subst; replace (batch_pre - (batch_pre - k_2)) with k_2 by lia; fa_chain output_pre k_2 L_2; loop_exists output_pre; entailer!; first [ ua_conv | pref_chain | (simpl in *; lia) ].
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_10_3 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_10_3.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_10_3; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_8 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_8.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_8; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_33_pure : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_33_pure.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_33_pure; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_49_pure : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_49_pure.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_49_pure; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_78 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_78.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_78; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_105 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_105.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_105, xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_105_aux; intros _; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_127 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_127.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_127, xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_127_aux; intros _; vc_auto.
Qed.
