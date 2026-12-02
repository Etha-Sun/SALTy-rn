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

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_8 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_8.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_8; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_40 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_40.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_40; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_72 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_72.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_safety_wit_72; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_2 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_2.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_2; left; intros; pre_process; subst; replace (batch_pre - (batch_pre - k_2)) with k_2 by lia; fa_chain output_pre k_2 L_2; loop_exists output_pre; entailer!; first [ ua_conv | pref_chain | (simpl in *; lia) ].
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_10_1 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_10_1.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_entail_wit_10_1; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_7_pure : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_7_pure.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_7_pure; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_32_pure : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_32_pure.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_32_pure; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_48_pure : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_48_pure.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_48_pure; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_76 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_76.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_76; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_104 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_104.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_104, xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_104_aux; intros _; vc_auto.
Qed.

Lemma proof_of_xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_126 : xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_126.
Proof.
unfold xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_126, xnn_qs8_f32_vcvt_ukernel__avx2_u16_partial_solve_wit_126_aux; intros _; vc_auto.
Qed.
