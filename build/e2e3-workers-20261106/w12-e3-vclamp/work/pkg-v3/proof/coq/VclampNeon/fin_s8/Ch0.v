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
Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_safety_wit_1 : xnn_s8_vclamp_ukernel__neon_u64_safety_wit_1.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_safety_wit_1; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_safety_wit_17 : xnn_s8_vclamp_ukernel__neon_u64_safety_wit_17.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_safety_wit_17; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_safety_wit_33 : xnn_s8_vclamp_ukernel__neon_u64_safety_wit_33.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_safety_wit_33; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_entail_wit_4 : xnn_s8_vclamp_ukernel__neon_u64_entail_wit_4.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_entail_wit_4; right; intros. Exists 0. Exists q_2. entailer!; try (rewrite sizeof_char; lia).
replace (64 * q_2 + 8 * 0) with (64 * q_2) by lia. entailer!.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_3 : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_3.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_3, xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_3_aux; intros _; intros. entailer!.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_13 : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_13.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_13, xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_13_aux; intros _; try left; intros. entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxS).
all: try (rewrite sizeof_char in *).
all: try (match goal with |- CharArray.undef_full ?o ?m |-- CharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_28 : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_28.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_28; try left; intros; try (unfold UndefStructPredint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxS).
all: try (rewrite sizeof_char in *).
all: try (match goal with |- CharArray.undef_full ?p ?n |-- CharArray.undef_full ?p' ?n' => replace p' with p by lia; replace n' with n by lia; entailer! end).
all: try (match goal with |- CharArray.full ?o ?b ?l2 ** CharArray.full ?op ?K ?l1 |-- CharArray.full ?op ?K2 (?l1 ++ ?l2) => replace K2 with (K + b) by lia; apply (merge2 op o K b l1 l2); [lia | lia | rewrite sizeof_char; lia] end).
all: try lia.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_39 : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_39.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_39; intros. entailer!.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_51 : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_51.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_51; intros. entailer!.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_60_pure : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_60_pure.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_60_pure; intros. entailer!.

Qed.

