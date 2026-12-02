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
Require Import VclampNeon.NeonAuto.
Local Open Scope sac.
From VclampNeon Require Import bytes_s8_strategy_goal.
From VclampNeon Require Import bytes_s8_strategy_proof.
Require Import VclampNeon.kernel_goal.
Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_safety_wit_15 : xnn_s8_vclamp_ukernel__neon_u64_safety_wit_15.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_safety_wit_15; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_safety_wit_31 : xnn_s8_vclamp_ukernel__neon_u64_safety_wit_31.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_safety_wit_31; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_entail_wit_2 : xnn_s8_vclamp_ukernel__neon_u64_entail_wit_2.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_entail_wit_2; right; intros; Exists 0; entailer!; try (rewrite sizeof_char; lia).
rewrite a_out_zero. rewrite CharArray.full_empty. entailer!.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_2 : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_2.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_2, xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_2_aux; intros _; intros. entailer!.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_12 : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_12.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_12; try left; intros.
repeat (match goal with |- context [Znth ?e ?l ?d] => generalize (Znth e l d) end).
intros.
try (unfold UndefStructPredint8x16_t).
try entailer!.
try csimpl.
entailer!.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_26 : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_26.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_26; try left; intros; try (unfold UndefStructPredint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxS).
all: try (rewrite sizeof_char in *).
all: try (match goal with |- CharArray.undef_full ?p ?n |-- CharArray.undef_full ?p' ?n' => replace p' with p by lia; replace n' with n by lia; entailer! end).
all: try (match goal with |- CharArray.full ?o ?b ?l2 ** CharArray.full ?op ?K ?l1 |-- CharArray.full ?op ?K2 (?l1 ++ ?l2) => replace K2 with (K + b) by lia; apply (merge2 op o K b l1 l2); [lia | lia | rewrite sizeof_char; lia] end).
all: try lia.
Show.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_37 : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_37.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_37, xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_37_aux; intros _; try left; intros. entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxS).
all: try (rewrite sizeof_char in *).
all: try (match goal with |- CharArray.undef_full ?o ?m |-- CharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_50_pure : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_50_pure.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_50_pure; intros. entailer!.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_59_pure : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_59_pure.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_59_pure; try left; intros; try (unfold UndefStructPredint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxS).
all: try (rewrite sizeof_char in *).
all: try (match goal with |- CharArray.undef_full ?o ?m |-- CharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

