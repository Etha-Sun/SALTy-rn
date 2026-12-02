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
Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_2 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_2.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_2; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_18 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_18.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_18; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_34 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_34.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_34; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_entail_wit_5 : xnn_u8_vclamp_ukernel__neon_u64_entail_wit_5.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_entail_wit_5; left; intros.
prop_apply (UCharArray_full_range_pure L0 input_pre (batch_pre + 15)). Intros.
match goal with H : Forall _ L0 |- _ => pose proof (fun i => Znth_uchar_range L0 i H) as HL end.
pose proof (tail8_u L0 (Z.quot (input - input_pre) sizeof(UCHAR)) lo hi retval retval_2 retval_3 retval_4 retval_5 HL ltac:(lia) ltac:(lia) PreH6 PreH4 PreH3 PreH2 PreH1) as Hl.
assert (HB : Z.quot (input - input_pre) sizeof(UCHAR) = 64 * q_2 + 8 * k_2) by (apply idxQu; assumption).
rewrite HB in Hl.
Exists (k_2 + 1). Exists q_2.
entailer!.
assert (HQ : Z.quot batch_pre 64 = q_2) by (apply quot64_unique; lia).
assert (HM : forall l1 l2, UCharArray.full output_pre (64 * q_2 + 8 * k_2) l1 ** UCharArray.full output 8 l2
   |-- UCharArray.full output_pre (64 * q_2 + 8 * k_2 + 8) (l1 ++ l2)).
{ intros. pose proof (UCharArray.full_merge_to_full output_pre (64 * q_2 + 8 * k_2) (64 * q_2 + 8 * k_2 + 8) l1 l2) as H1.
  replace (64 * q_2 + 8 * k_2 + 8 - (64 * q_2 + 8 * k_2)) with 8 in H1 by lia.
  replace output with (output_pre + (64 * q_2 + 8 * k_2) * sizeof(UCHAR)) by (rewrite PreH23; lia).
  apply H1. lia. }
rewrite (vlist8_lanes_u retval_5 (fun j => clampmM (Znth (64 * q_2 + 8 * k_2 + j) L0 0) lo hi) Hl).
sep_apply HM.
replace (64 * q_2 + 8 * (k_2 + 1)) with (64 * q_2 + 8 * k_2 + 8) by lia.
rewrite (a_out_step_mM lo hi batch_pre L0 (64 * q_2 + 8 * k_2) 8) by (try rewrite HQ; lia).
replace (batch - 8) with (batch_pre - 64 * q_2 - 8 * k_2 - 8) by lia.
entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_4_pure : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_4_pure.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_4_pure; intros. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_14 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_14.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_14; try left; intros.
repeat (match goal with |- context [Znth ?e ?l ?d] => generalize (Znth e l d) end).
intros.
try (unfold UndefStructPreduint8x16_t).
try entailer!.
try csimpl.
entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_29 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_29.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_29; intros. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_40 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_40.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_40; intros. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_52 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_52.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_52; intros. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_60 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_60.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_60, xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_60_aux; intros _; try left; intros; try (unfold UndefStructPreduint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?o ?m |-- UCharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

