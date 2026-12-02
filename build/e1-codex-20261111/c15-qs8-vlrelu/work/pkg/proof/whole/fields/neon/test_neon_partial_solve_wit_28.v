From Coq Require Import ZArith Lia List.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qlr Require Import Model MemoryFacts.
From QlrNeon Require Import unit_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_partial_solve_wit_28 : test_neon_partial_solve_wit_28.
Proof. unfold test_neon_partial_solve_wit_28, test_neon_partial_solve_wit_28_pure, test_neon_partial_solve_wit_28_aux; pre_process_default; entailer!. Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_28.
