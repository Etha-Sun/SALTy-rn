Require Import Coq.ZArith.ZArith Coq.micromega.Psatz.
From CmpLogic Require Import CmpLogic.
From RmaxCmp Require Import comparator_goal.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Ltac obs_tac :=
  pre_process; unfold outputs_related in *; unfold bit_same in *; subst; unfold returned_one in *; entailer!; try reflexivity;
  exfalso; eauto using outputs_related_ne_left_self_eq_false, outputs_related_ne_right_self_eq_false.

Module CheckedComparator : comparator_goal.VC_Correct.
Lemma proof_of_preserve_float_return_wit_1 : preserve_float_return_wit_1.
Proof. unfold preserve_float_return_wit_1; try left; obs_tac. Qed.
Lemma proof_of_check_observation_safety_wit_1 : check_observation_safety_wit_1.
Proof. unfold check_observation_safety_wit_1; try left; obs_tac. Qed.
Lemma proof_of_check_observation_safety_wit_2 : check_observation_safety_wit_2.
Proof. unfold check_observation_safety_wit_2; try left; obs_tac. Qed.
Lemma proof_of_check_observation_safety_wit_3 : check_observation_safety_wit_3.
Proof. unfold check_observation_safety_wit_3; try left; obs_tac. Qed.
Lemma proof_of_check_observation_safety_wit_4 : check_observation_safety_wit_4.
Proof. unfold check_observation_safety_wit_4; try left; obs_tac. Qed.
Lemma proof_of_check_observation_return_wit_1 : check_observation_return_wit_1.
Proof. unfold check_observation_return_wit_1; try left; obs_tac. Qed.
Lemma proof_of_check_observation_return_wit_2 : check_observation_return_wit_2.
Proof. unfold check_observation_return_wit_2; try left; obs_tac. Qed.
Lemma proof_of_check_observation_return_wit_3 : check_observation_return_wit_3.
Proof. unfold check_observation_return_wit_3; try left; obs_tac. Qed.
Lemma proof_of_check_observation_return_wit_4 : check_observation_return_wit_4.
Proof. unfold check_observation_return_wit_4; try left; obs_tac. Qed.
Lemma proof_of_check_observation_partial_solve_wit_1 : check_observation_partial_solve_wit_1.
Proof. unfold check_observation_partial_solve_wit_1; try left; obs_tac. Qed.
Lemma proof_of_check_observation_partial_solve_wit_2 : check_observation_partial_solve_wit_2.
Proof. unfold check_observation_partial_solve_wit_2; try left; obs_tac. Qed.
Lemma proof_of_check_observation_partial_solve_wit_3 : check_observation_partial_solve_wit_3.
Proof. unfold check_observation_partial_solve_wit_3; try left; obs_tac. Qed.
Lemma proof_of_check_observation_partial_solve_wit_4 : check_observation_partial_solve_wit_4.
Proof. unfold check_observation_partial_solve_wit_4; try left; obs_tac. Qed.
Lemma proof_of_same_lane_return_wit_1 : same_lane_return_wit_1.
Proof. unfold same_lane_return_wit_1; try left; obs_tac. Qed.
Lemma proof_of_same_lane_partial_solve_wit_1_pure : same_lane_partial_solve_wit_1_pure.
Proof. unfold same_lane_partial_solve_wit_1_pure; intros; entailer!. Qed.
Lemma proof_of_same_lane_partial_solve_wit_1 : same_lane_partial_solve_wit_1.
Proof. unfold same_lane_partial_solve_wit_1, same_lane_partial_solve_wit_1_aux; intro _H; try left; obs_tac. Qed.
Lemma proof_of_compare_outputs_return_wit_1 : compare_outputs_return_wit_1.
Proof. unfold compare_outputs_return_wit_1; try left; obs_tac. Qed.
Lemma proof_of_compare_outputs_partial_solve_wit_1_pure : compare_outputs_partial_solve_wit_1_pure.
Proof. unfold compare_outputs_partial_solve_wit_1_pure; intros; entailer!. Qed.
Lemma proof_of_compare_outputs_partial_solve_wit_1 : compare_outputs_partial_solve_wit_1.
Proof. unfold compare_outputs_partial_solve_wit_1, compare_outputs_partial_solve_wit_1_aux; intro _H; try left; obs_tac. Qed.
End CheckedComparator.
