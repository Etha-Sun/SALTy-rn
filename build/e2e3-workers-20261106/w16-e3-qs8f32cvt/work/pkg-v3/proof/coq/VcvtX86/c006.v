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

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_7 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_7.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_7; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_39 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_39.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_39; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_71 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_71.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_71; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_1 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_1.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_1; left; intros; pre_process; subst; Exists (nil : list fp32) 0; entailer!; first [ apply cvt_pref_a_nil | lia | (eapply derivable1_trans; [ | apply (proj2 (FloatArray.full_empty output_pre 0)) ]; entailer!) ].
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_9_7 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_9_7.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_9_7; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_6 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_6.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_6; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_31 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_31.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_31, xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_31_aux; intros _; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_47 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_47.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_47, xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_47_aux; intros _; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_75 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_75.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_75; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_104_pure : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_104_pure.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_104_pure; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_126_pure : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_126_pure.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_126_pure; vc_auto.
Qed.
