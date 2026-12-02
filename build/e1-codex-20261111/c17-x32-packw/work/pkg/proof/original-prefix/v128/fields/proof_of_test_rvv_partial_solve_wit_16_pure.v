From Coq Require Import ZArith List Lia Ring.
From SimpleC.SL Require Import SeparationLogic.
From VektoRvv Require Import RvvModel.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts packw_strategy_proof.
From C17Initial Require Import InitialFacts.
From C17Rvv128 Require Import kernel_goal.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_partial_solve_wit_16_pure : test_rvv_partial_solve_wit_16_pure.
Proof. LLM_pre_process ltac:(lia); try solve[entailer_with ltac:(lia)|lia|reflexivity]. Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_16_pure.
