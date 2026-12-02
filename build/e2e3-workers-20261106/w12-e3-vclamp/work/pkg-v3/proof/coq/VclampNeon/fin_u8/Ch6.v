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
Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_7 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_7.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_7; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_23 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_23.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_23; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_safety_wit_39 : xnn_u8_vclamp_ukernel__neon_u64_safety_wit_39.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_safety_wit_39; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_return_wit_5 : xnn_u8_vclamp_ukernel__neon_u64_return_wit_5.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_return_wit_5; left; intros.
prop_apply (UCharArray_full_range_pure L0 input_pre (batch_pre + 15)). Intros.
match goal with H : Forall _ L0 |- _ => pose proof (fun i => Znth_uchar_range L0 i H) as HL end.
pose proof (tail8_u L0 (Z.quot (input - input_pre) sizeof(UCHAR)) lo hi retval retval_2 retval_3 retval_4 retval_5 HL
  ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hl.
assert (HB : Z.quot (input - input_pre) sizeof(UCHAR) = 64 * q + 8 * k) by (apply idxQu; assumption).
rewrite HB in Hl.
assert (Hbn : batch = 6) by (apply (land_pat_110 batch ltac:(lia) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption))).
assert (Hbp : batch_pre = 64 * q + 8 * k + 6) by lia.
assert (HQ : Z.quot batch_pre 64 = q) by (apply quot64_unique; lia).
repeat match goal with
  | H : ?x = ext8 _ _ _ |- _ => is_var x; subst x
  | H : ?x = ?y |- _ => is_var x; is_var y; subst x
  end.
subst batch_pre.
entailer!.
repeat rewrite ext8_lane_u by lia.
repeat rewrite Hl by lia.
pose proof (fun l1 l2 => merge_outu output_pre output (64 * q + 8 * k) 4 2 l1 l2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as HM.
sep_apply HM.
try (match goal with |- context[UCharArray.undef_full _ ?m] => replace m with 0 by lia; rewrite UCharArray.undef_full_empty end).
match goal with |- UCharArray.full _ ?m _ ** _ |-- UCharArray.full _ ?m' _ => replace m with m' by lia
  | |- UCharArray.full _ ?m _ |-- UCharArray.full _ ?m' _ => replace m with m' by lia end.
rewrite (a_out_step_mM lo hi _ L0 (64 * q + 8 * k) 6) by (try rewrite HQ; lia).
match goal with |- UCharArray.full _ _ ?X ** _ |-- UCharArray.full _ _ (?A ++ ?V) => assert (E : X = A ++ V)
  | |- UCharArray.full _ _ ?X |-- UCharArray.full _ _ (?A ++ ?V) => assert (E : X = A ++ V) end.
{ rewrite <- !app_assoc. f_equal; try (unfold vgen, vlist4, vlist2, vlist1; simpl; reflexivity). }
rewrite E. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_7_pure : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_7_pure.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_7_pure; intros. entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_18 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_18.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_18; try left; intros.
repeat (match goal with |- context [Znth ?e ?l ?d] => generalize (Znth e l d) end).
intros.
try (unfold UndefStructPreduint8x16_t).
try entailer!.
try csimpl.
entailer!.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_33 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_33.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_33, xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_33_aux; intros _; try left; intros; try (unfold UndefStructPreduint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?o ?m |-- UCharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_43 : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_43.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_43, xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_43_aux; intros _; try left; intros. entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxSu).
all: try (rewrite sizeof_uchar in *).
all: try (match goal with |- UCharArray.undef_full ?o ?m |-- UCharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

Lemma proof_of_xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_55_pure : xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_55_pure.
Proof.
unfold xnn_u8_vclamp_ukernel__neon_u64_partial_solve_wit_55_pure; intros. entailer!.

Qed.

