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
Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_16 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_16.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_16; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_32 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_32.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_32; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_entail_wit_3 : xnn_u8_vclamp_ukernel__neon_u64_entail_wit_3.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_entail_wit_3; right; intros.
rewrite !idxEu.
rewrite (idxQu _ _ _ PreH19).
Exists (q_2 + 1).
entailer!.
assert (HM : forall l1 l2, UCharArray.full output_pre (64 * q_2 + 16) l1 ** UCharArray.full (output + 16 * sizeof(UCHAR)) (16 + 16 + 16) l2
   |-- UCharArray.full output_pre (64 * q_2 + 64) (l1 ++ l2)).
{ intros. pose proof (UCharArray.full_merge_to_full output_pre (64 * q_2 + 16) (64 * q_2 + 64) l1 l2) as H1.
  replace (64 * q_2 + 64 - (64 * q_2 + 16)) with (16 + 16 + 16) in H1 by lia.
  replace (output + 16 * sizeof(UCHAR)) with (output_pre + (64 * q_2 + 16) * sizeof(UCHAR)) by (rewrite PreH20, sizeof_uchar; lia).
  apply H1. lia. }
sep_apply HM.
replace (64 * (q_2 + 1)) with (64 * q_2 + 64) by lia.
pose proof (quot64_bounds batch_pre ltac:(lia)) as HQ.
rewrite (a_out_step_MM lo hi batch_pre L0 (64 * q_2) 64) by lia.
match goal with |- UCharArray.full _ _ ?X |-- UCharArray.full _ _ (?A ++ ?V) =>
  assert (E : X = A ++ V) end.
{ rewrite <- !app_assoc. f_equal; try (unfold vgen, vlist16, u8_min, u8_max, clampMM; simpl; reflexivity). }
rewrite E. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_3_pure : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_3_pure.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_3_pure; intros. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_13_pure : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_13_pure.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_13_pure; try left; intros; try (unfold UndefStructPreduint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?o ?m |-- UCharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_27 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_27.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_27; intros. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_38 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_38.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_38; intros. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_50 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_50.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_50, xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_50_aux; intros _; try left; intros. entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?p ?n |-- UCharArray.undef_full ?p' ?n' => replace p' with p by lia; replace n' with n by lia; entailer! end).
all: try (match goal with |- UCharArray.full ?o ?b ?l2 ** UCharArray.full ?op ?K ?l1 |-- UCharArray.full ?op ?K2 (?l1 ++ ?l2) => replace K2 with (K + b) by lia; apply (merge2u op o K b l1 l2); [lia | lia | rewrite sizeof_uchar; lia] end).
all: try lia.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_59 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_59.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_59, xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_59_aux; intros _; try left; intros; try (unfold UndefStructPreduint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?o ?m |-- UCharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

