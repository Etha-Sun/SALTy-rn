From Coq Require Import ZArith Lia List.
From VekLib Require Import Vspec.
From VekBridges8rminmax Require Import bridge_goal.
From VektoSpec Require Import Observation.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Module CheckedBridge : bridge_goal.VC_Correct.
Lemma proof_of_compare_outputs2_safety_wit_1 : compare_outputs2_safety_wit_1.
Proof. unfold compare_outputs2_safety_wit_1; intros; entailer!. Qed.
Lemma proof_of_compare_outputs2_safety_wit_2 : compare_outputs2_safety_wit_2.
Proof. unfold compare_outputs2_safety_wit_2; intros; entailer!. Qed.
Lemma proof_of_compare_outputs2_return_wit_1 : compare_outputs2_return_wit_1.
Proof. unfold compare_outputs2_return_wit_1; first [ (right; intros; unfold outputs_related in *; exfalso; lia) | (left; intros; unfold returned_one, outputs_related in *; entailer!) ]. Qed.
Lemma proof_of_compare_outputs2_return_wit_2 : compare_outputs2_return_wit_2.
Proof. unfold compare_outputs2_return_wit_2; first [ (right; intros; unfold outputs_related in *; exfalso; lia) | (left; intros; unfold returned_one, outputs_related in *; entailer!) ]. Qed.
Lemma proof_of_compare_outputs2_return_wit_3 : compare_outputs2_return_wit_3.
Proof. unfold compare_outputs2_return_wit_3; first [ (right; intros; unfold outputs_related in *; exfalso; lia) | (left; intros; unfold returned_one, outputs_related in *; entailer!) ]. Qed.
Lemma proof_of_equivalent_safety_wit_1 : equivalent_safety_wit_1.
Proof. unfold equivalent_safety_wit_1; intros; entailer!. Qed.
Lemma proof_of_equivalent_safety_wit_2 : equivalent_safety_wit_2.
Proof. unfold equivalent_safety_wit_2; intros; entailer!. Qed.
Lemma proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Proof. unfold equivalent_return_wit_1; left; intros; unfold returned_one in *; subst.
  Exists (rmax_values Imax n_pre A) (rmax_values Imax n_pre A) (rmin_values Imin n_pre A) (rmin_values Imin n_pre A).
  entailer!; try (unfold outputs_related; reflexivity). Qed.
Lemma proof_of_equivalent_partial_solve_wit_1_pure : equivalent_partial_solve_wit_1_pure.
Proof. unfold equivalent_partial_solve_wit_1_pure; intros; entailer!; try (unfold outputs_related; reflexivity). Qed.
Lemma proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Proof. unfold equivalent_partial_solve_wit_1, equivalent_partial_solve_wit_1_aux; intro _H; intros; entailer!; try (unfold outputs_related; reflexivity). Qed.
Lemma proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Proof. unfold equivalent_partial_solve_wit_2_pure; intros; entailer!; try (unfold outputs_related; reflexivity). Qed.
Lemma proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.
Proof. unfold equivalent_partial_solve_wit_2, equivalent_partial_solve_wit_2_aux; intro _H; intros; entailer!; try (unfold outputs_related; reflexivity). Qed.
Lemma proof_of_equivalent_partial_solve_wit_3_pure : equivalent_partial_solve_wit_3_pure.
Proof. unfold equivalent_partial_solve_wit_3_pure; left; intros; entailer!; try (unfold outputs_related; reflexivity). Qed.
Lemma proof_of_equivalent_partial_solve_wit_3 : equivalent_partial_solve_wit_3.
Proof. unfold equivalent_partial_solve_wit_3, equivalent_partial_solve_wit_3_aux; intro _H; intros; entailer!; try (unfold outputs_related; reflexivity). Qed.
End CheckedBridge.
