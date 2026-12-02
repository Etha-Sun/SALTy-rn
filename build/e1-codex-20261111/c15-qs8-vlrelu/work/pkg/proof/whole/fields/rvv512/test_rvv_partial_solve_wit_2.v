From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qlr Require Import Model MemoryFacts.
From QlrRvv512 Require Import unit_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_partial_solve_wit_2 : test_rvv_partial_solve_wit_2.
Proof. unfold test_rvv_partial_solve_wit_2, test_rvv_partial_solve_wit_2_pure, test_rvv_partial_solve_wit_2_aux; pre_process_default; entailer!. Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_2.
