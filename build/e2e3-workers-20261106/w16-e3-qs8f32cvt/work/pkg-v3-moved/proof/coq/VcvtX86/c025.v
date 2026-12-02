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

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_26 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_26.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_26; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_58 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_58.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_58; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_90 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_90.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_90; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_8_1 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_8_1.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_8_1; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_return_wit_5 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_return_wit_5.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_return_wit_5; ret_tac output_pre batch_pre zp sc X.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_22_pure : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_22_pure.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_22_pure; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_41_pure : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_41_pure.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_41_pure; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_62 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_62.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_62; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_94 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_94.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_94; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_114 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_114.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_114; vc_unf; pre_fast; subst; vc_u2u; vc_exs; entailer!; vc_undef_addr; try cancel.
Qed.
