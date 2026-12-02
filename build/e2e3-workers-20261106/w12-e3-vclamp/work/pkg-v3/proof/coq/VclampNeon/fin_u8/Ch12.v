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
Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_13 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_13.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_13; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_29 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_29.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_29; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_45 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_45.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_45; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_1 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_1.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_1, xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_1_aux; intros _; intros. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_11_pure : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_11_pure.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_11_pure; try left; intros; try (unfold UndefStructPreduint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?o ?m |-- UCharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_24 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_24.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_24; try left; intros.
repeat (match goal with |- context [Znth ?e ?l ?d] => generalize (Znth e l d) end).
intros.
try (unfold UndefStructPreduint8x16_t).
try entailer!.
try csimpl.
entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_36 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_36.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_36, xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_36_aux; intros _; try left; intros.
repeat (match goal with |- context [Znth ?e ?l ?d] => generalize (Znth e l d) end).
intros.
try (rewrite sizeof_uchar in *).
try (rewrite Z.quot_1_r in *).
try (unfold UndefStructPreduint8x16_t).
all: try entailer!.
all: try csimpl.
all: try entailer!.
all: try (match goal with |- context [UCharArray.undef_full (?o + (16 + 16) * 1 + 16 * 1) _] => replace (o + (16 + 16) * 1 + 16 * 1) with (o + (16 + 16 + 16) * 1) by lia end).
all: try (match goal with |- context [UCharArray.full (?o + 16 * 1) 16 ?a] => match goal with |- context [UCharArray.full (o + (16 + 16) * 1) 16 ?b] => sep_apply (merge2u (o + 16 * 1) (o + (16 + 16) * 1) 16 16 a b ltac:(lia) ltac:(lia) ltac:(rewrite sizeof_uchar; lia)) end end).
all: try entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_49_pure : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_49_pure.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_49_pure; try left; intros; try (unfold UndefStructPreduint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?o ?m |-- UCharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_58_pure : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_58_pure.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_58_pure; try left; intros; try (unfold UndefStructPreduint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?o ?m |-- UCharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

