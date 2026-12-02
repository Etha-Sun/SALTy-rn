From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import RvvState.
From RdsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_partial_solve_wit_24_pure : test_rvv_partial_solve_wit_24_pure.
Proof. unfold test_rvv_partial_solve_wit_24_pure; intros; pre_process; entailer_with ltac:(lia). Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_24_pure.
