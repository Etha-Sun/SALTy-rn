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
Require Import VclampSpec.VclampSpec.
Require Import VclampNeon.NeonModel.
Require Import VclampNeon.NeonLemmas.
Require Import VclampNeon.NeonLemmasU8.
Require Import VclampNeon.NeonAuto.
Local Open Scope sac.
From VclampNeon Require Import bytes_u8_strategy_goal.
From VclampNeon Require Import bytes_u8_strategy_proof.
Require Import VclampNeon.kernel_u8_goal.
Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_12 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_12.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_12; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_28 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_28.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_28; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_44 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_44.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_44; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_1_pure : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_1_pure.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_1_pure; intros. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_10 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_10.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_10; try left; intros.
repeat (match goal with |- context [Znth ?e ?l ?d] => generalize (Znth e l d) end).
intros.
try (unfold UndefStructPreduint8x16_t).
try entailer!.
try csimpl.
entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_23 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_23.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_23; intros. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_36_pure : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_36_pure.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_36_pure; intros. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_48 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_48.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_48; intros. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_57 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_57.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_57, xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_57_aux; intros _; try left; intros; try (unfold UndefStructPreduint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?o ?m |-- UCharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

