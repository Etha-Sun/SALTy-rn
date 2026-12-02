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
Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_14 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_14.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_14; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_30 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_30.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_30; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_entail_wit_1 : xnn_u8_vclamp_ukernel__neon_u64_entail_wit_1.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_entail_wit_1; right; intros; entailer!; rewrite sizeof_uchar; first [apply Z.mod_1_r | apply Z.rem_1_r].

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_2_pure : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_2_pure.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_2_pure; intros. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_11 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_11.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_11, xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_11_aux; intros _; try left; intros. entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?o ?m |-- UCharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_25 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_25.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_25; try left; intros; try (unfold UndefStructPreduint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?p ?n |-- UCharArray.undef_full ?p' ?n' => replace p' with p by lia; replace n' with n by lia; entailer! end).
all: try (match goal with |- UCharArray.full ?o ?b ?l2 ** UCharArray.full ?op ?K ?l1 |-- UCharArray.full ?op ?K2 (?l1 ++ ?l2) => replace K2 with (K + b) by lia; apply (merge2u op o K b l1 l2); [lia | lia | rewrite sizeof_uchar; lia] end).
all: try lia.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_37_pure : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_37_pure.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_37_pure; try left; intros; try (unfold UndefStructPreduint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?o ?m |-- UCharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_49 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_49.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_49, xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_49_aux; intros _; try left; intros; try (unfold UndefStructPreduint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?o ?m |-- UCharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_58 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_58.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_58, xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_58_aux; intros _; try left; intros; try (unfold UndefStructPreduint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?o ?m |-- UCharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

