From KernelRvv Require Import kernel_goal Tactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_partial_solve_wit_20_pure : test_rvv_partial_solve_wit_20_pure.
Proof. unfold test_rvv_partial_solve_wit_20_pure;k_intro;k_pure. Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_20_pure.
