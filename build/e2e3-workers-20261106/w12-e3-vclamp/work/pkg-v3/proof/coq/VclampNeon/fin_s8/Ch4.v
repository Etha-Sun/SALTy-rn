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
Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_safety_wit_5 : xnn_s8_vclamp_ukernel__neon_u64_safety_wit_5.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_safety_wit_5; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_safety_wit_21 : xnn_s8_vclamp_ukernel__neon_u64_safety_wit_21.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_safety_wit_21; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_safety_wit_37 : xnn_s8_vclamp_ukernel__neon_u64_safety_wit_37.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_safety_wit_37; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia).

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_return_wit_3 : xnn_s8_vclamp_ukernel__neon_u64_return_wit_3.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_return_wit_3; left; intros.
prop_apply (CharArray_full_range_pure L0 input_pre (batch_pre + 15)). Intros.
match goal with H : Forall _ L0 |- _ => pose proof (fun i => Znth_char_range L0 i H) as HL end.
pose proof (tail8_s L0 (Z.quot (input - input_pre) sizeof(CHAR)) lo hi retval retval_2 retval_3 retval_4 retval_5 HL
  ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hl.
assert (HB : Z.quot (input - input_pre) sizeof(CHAR) = 64 * q + 8 * k) by (apply idxQ; assumption).
rewrite HB in Hl.
assert (Hbn : batch = 5) by (apply (land_pat_101 batch ltac:(lia) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption))).
assert (Hbp : batch_pre = 64 * q + 8 * k + 5) by lia.
assert (HQ : Z.quot batch_pre 64 = q) by (apply quot64_unique; lia).
repeat match goal with
  | H : ?x = ext8 _ _ _ |- _ => is_var x; subst x
  | H : ?x = ?y |- _ => is_var x; is_var y; subst x
  end.
subst batch_pre.
entailer!.
repeat rewrite ext8_lane_s by lia.
repeat rewrite Hl by lia.
pose proof (fun l1 l2 => merge_out output_pre output (64 * q + 8 * k) 4 1 l1 l2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as HM.
sep_apply HM.
try (match goal with |- context[CharArray.undef_full _ ?m] => replace m with 0 by lia; rewrite CharArray.undef_full_empty end).
match goal with |- CharArray.full _ ?m _ ** _ |-- CharArray.full _ ?m' _ => replace m with m' by lia
  | |- CharArray.full _ ?m _ |-- CharArray.full _ ?m' _ => replace m with m' by lia end.
rewrite (a_out_step_mM lo hi _ L0 (64 * q + 8 * k) 5) by (try rewrite HQ; lia).
match goal with |- CharArray.full _ _ ?X ** _ |-- CharArray.full _ _ (?A ++ ?V) => assert (E : X = A ++ V)
  | |- CharArray.full _ _ ?X |-- CharArray.full _ _ (?A ++ ?V) => assert (E : X = A ++ V) end.
{ rewrite <- !app_assoc. f_equal; try (unfold vgen, vlist4, vlist2, vlist1; simpl; reflexivity). }
rewrite E. entailer!.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_5 : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_5.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_5, xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_5_aux; intros _; intros. entailer!.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_16 : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_16.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_16; try left; intros.
repeat (match goal with |- context [Znth ?e ?l ?d] => generalize (Znth e l d) end).
intros.
try (unfold UndefStructPredint8x16_t).
try entailer!.
try csimpl.
entailer!.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_32 : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_32.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_32; try left; intros; try (unfold UndefStructPredint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxS).
all: try (rewrite sizeof_char in *).
all: try (match goal with |- CharArray.undef_full ?p ?n |-- CharArray.undef_full ?p' ?n' => replace p' with p by lia; replace n' with n by lia; entailer! end).
all: try (match goal with |- CharArray.full ?o ?b ?l2 ** CharArray.full ?op ?K ?l1 |-- CharArray.full ?op ?K2 (?l1 ++ ?l2) => replace K2 with (K + b) by lia; apply (merge2 op o K b l1 l2); [lia | lia | rewrite sizeof_char; lia] end).
all: try lia.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_42 : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_42.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_42, xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_42_aux; intros _; try left; intros; try (unfold UndefStructPredint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxS).
all: try (rewrite sizeof_char in *).
all: try (match goal with |- CharArray.undef_full ?o ?m |-- CharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

Lemma proof_of_xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_54_pure : xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_54_pure.
Proof.
unfold xnn_s8_vclamp_ukernel__neon_u64_partial_solve_wit_54_pure; try left; intros; try (unfold UndefStructPredint8x16_t; csimpl). entailer!.
all: try (match goal with H : context[Z.land ?b _] |- _ => pose proof (land_bits b ltac:(lia)) end).
all: try (repeat rewrite idxS).
all: try (rewrite sizeof_char in *).
all: try (match goal with |- CharArray.undef_full ?o ?m |-- CharArray.undef_full ?o ?m' => replace m' with m by lia; entailer! end).
all: try lia.

Qed.

