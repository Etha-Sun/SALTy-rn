From Coq Require Import ZArith List Lia.
Require Import SetsClass.SetsClass. Import SetsNotation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From IbSpec Require Import IbSpec.
From VektoSpec Require Import Observation Refl.
From IbStrat Require Import float_array_strategy_goal float_array_strategy_proof ptr_array_strategy_goal ptr_array_strategy_proof.
From IbBridge Require Import bridge_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Module CheckedBridge : bridge_goal.VC_Correct.
Include CheckedFloatArray.
Include CheckedPtrArray.

Lemma proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Proof.
  unfold equivalent_return_wit_1; right; intros; entailer_with ltac:(lia).
  apply outputs_related_refl.
Qed.

Lemma proof_of_equivalent_partial_solve_wit_1_pure : equivalent_partial_solve_wit_1_pure.
Proof. unfold equivalent_partial_solve_wit_1_pure; intros; entailer_with ltac:(lia). Qed.

Lemma proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Proof. unfold equivalent_partial_solve_wit_1; intros _; unfold equivalent_partial_solve_wit_1_aux; intros; entailer_with ltac:(lia). Qed.

Lemma proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Proof. unfold equivalent_partial_solve_wit_2_pure; intros; entailer_with ltac:(lia). Qed.

Lemma proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.
Proof. unfold equivalent_partial_solve_wit_2; intros _; unfold equivalent_partial_solve_wit_2_aux; intros; entailer_with ltac:(lia). Qed.

End CheckedBridge.
