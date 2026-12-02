Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From LutSpec Require Import LutSpec.
From Spec Require Import Observation.
From AvxStrat Require Import avx2_strategy_goal avx2_strategy_proof mod1_strategy_goal mod1_strategy_proof.
From Eq Require Import unit_exp_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Module Checked : unit_exp_goal.VC_Correct.
Include CheckedAvx2.
Include CheckedMod1.

Ltac kdiv :=
  match goal with
  | H : _ >= (?b + 127) ÷ 128 * 128 |- _ =>
      pose proof (Z.quot_rem (b + 127) 128 ltac:(lia));
      pose proof (Z.rem_bound_pos (b + 127) 128 ltac:(lia) ltac:(lia));
      pose proof (Z.quot_rem (b + 15) 16 ltac:(lia));
      pose proof (Z.rem_bound_pos (b + 15) 16 ltac:(lia) ltac:(lia))
  end;
  nia.

Lemma proof_of_equivalent_safety_wit_1 : equivalent_safety_wit_1.
Proof.
  unfold equivalent_safety_wit_1; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia.
Qed.

Lemma proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Proof.
  unfold equivalent_return_wit_1.
  right.
  intros.
  entailer!.
  - rewrite <- (sublist_split 0 N batch_pre A) by lia.
    apply sublist_self; lia.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_1_pure : equivalent_partial_solve_wit_1_pure.
Proof.
  unfold equivalent_partial_solve_wit_1_pure.
  right.
  intros.
  entailer!.
  all: kdiv.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Proof.
  unfold equivalent_partial_solve_wit_1; intros _; unfold equivalent_partial_solve_wit_1_aux; intros.
  entailer!.
  all: try apply Z.rem_1_r.
  all: try kdiv.
  all: try (match goal with H : Zlength ?l = ?n |- _ => rewrite <- H; entailer! end).
Qed.

Lemma proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Proof.
  unfold equivalent_partial_solve_wit_2_pure; intros; entailer!.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.
Proof.
  unfold equivalent_partial_solve_wit_2; intros _; unfold equivalent_partial_solve_wit_2_aux; intros.
  entailer!.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_3_pure : equivalent_partial_solve_wit_3_pure.
Proof.
  unfold equivalent_partial_solve_wit_3_pure; intros; entailer!.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_3 : equivalent_partial_solve_wit_3.
Proof.
  unfold equivalent_partial_solve_wit_3; intros _; unfold equivalent_partial_solve_wit_3_aux; intros.
  entailer!.
  all: try apply Z.rem_1_r.
  sep_apply_l_atomic (UCharArray.full_split_to_full input_pre batch_pre (Zlength A) A).
  - dump_pre_spatial.
    lia.
  - cancel.
Qed.

End Checked.
