From Coq Require Import ZArith List Lia Ring.
From AUXLib Require Import int_auto.
From SimpleC.SL Require Import SeparationLogic.
From VektoRvv Require Import RvvModel RvvArray.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts SparseOutputLoan packw_strategy_proof.
From C17Initial Require Import InitialFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
From C17Rvv512 Require Import kernel_goal StructLayout.
Local Opaque pw_output pw_data pw_tile_state.
Lemma proof_of_test_rvv_entail_wit_1_1:test_rvv_entail_wit_1_1.
Proof. unfold test_rvv_entail_wit_1_1. right. intros.
 apply coq_prop_andp_right;[entailer!|].
 unfold c17_initial_params. repeat split;assumption||reflexivity.
Qed. Print Assumptions proof_of_test_rvv_entail_wit_1_1.
