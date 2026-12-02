From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From RdsumBridge Require Import public_compare_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Module CheckedCompare : RdsumBridge.public_compare_goal.VC_Correct.
Lemma proof_of_rdsum_equal_i32_safety_wit_1 : RdsumBridge.public_compare_goal.rdsum_equal_i32_safety_wit_1.
Proof. unfold RdsumBridge.public_compare_goal.rdsum_equal_i32_safety_wit_1; intros; subst; pre_process; entailer!. Qed.
Lemma proof_of_rdsum_equal_i32_safety_wit_2 : RdsumBridge.public_compare_goal.rdsum_equal_i32_safety_wit_2.
Proof. unfold RdsumBridge.public_compare_goal.rdsum_equal_i32_safety_wit_2; intros; subst; pre_process; entailer!. Qed.
Lemma proof_of_rdsum_equal_i32_safety_wit_3 : RdsumBridge.public_compare_goal.rdsum_equal_i32_safety_wit_3.
Proof. unfold RdsumBridge.public_compare_goal.rdsum_equal_i32_safety_wit_3; intros; subst; pre_process; entailer!. Qed.
Lemma proof_of_rdsum_equal_i32_entail_wit_1 : RdsumBridge.public_compare_goal.rdsum_equal_i32_entail_wit_1.
Proof. unfold RdsumBridge.public_compare_goal.rdsum_equal_i32_entail_wit_1; intros; subst; pre_process; entailer!. Qed.
Lemma proof_of_rdsum_equal_i32_entail_wit_2 : RdsumBridge.public_compare_goal.rdsum_equal_i32_entail_wit_2.
Proof. unfold RdsumBridge.public_compare_goal.rdsum_equal_i32_entail_wit_2; intros; subst; pre_process; entailer!. Qed.
Lemma proof_of_rdsum_equal_i32_return_wit_1 : RdsumBridge.public_compare_goal.rdsum_equal_i32_return_wit_1.
Proof. unfold RdsumBridge.public_compare_goal.rdsum_equal_i32_return_wit_1; intros; subst; pre_process; entailer!. Qed.
Lemma proof_of_rdsum_equal_i32_partial_solve_wit_1_pure : RdsumBridge.public_compare_goal.rdsum_equal_i32_partial_solve_wit_1_pure.
Proof. unfold RdsumBridge.public_compare_goal.rdsum_equal_i32_partial_solve_wit_1_pure; intros; subst; pre_process; entailer!. Qed.
Lemma proof_of_rdsum_equal_i32_partial_solve_wit_1 : RdsumBridge.public_compare_goal.rdsum_equal_i32_partial_solve_wit_1.
Proof. unfold RdsumBridge.public_compare_goal.rdsum_equal_i32_partial_solve_wit_1, RdsumBridge.public_compare_goal.rdsum_equal_i32_partial_solve_wit_1_aux; intros; subst; pre_process; entailer!. Qed.
Lemma proof_of_rdsum_equal_i32_partial_solve_wit_2_pure : RdsumBridge.public_compare_goal.rdsum_equal_i32_partial_solve_wit_2_pure.
Proof. unfold RdsumBridge.public_compare_goal.rdsum_equal_i32_partial_solve_wit_2_pure; intros; subst; pre_process; entailer!. Qed.
Lemma proof_of_rdsum_equal_i32_partial_solve_wit_2 : RdsumBridge.public_compare_goal.rdsum_equal_i32_partial_solve_wit_2.
Proof. unfold RdsumBridge.public_compare_goal.rdsum_equal_i32_partial_solve_wit_2, RdsumBridge.public_compare_goal.rdsum_equal_i32_partial_solve_wit_2_aux; intros; subst; pre_process; entailer!. Qed.
End CheckedCompare.
