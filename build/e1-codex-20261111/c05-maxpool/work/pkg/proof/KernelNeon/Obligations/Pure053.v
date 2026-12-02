From KernelNeon Require Import kernel_goal Tactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_partial_solve_wit_53_pure : test_neon_partial_solve_wit_53_pure.
Proof. unfold test_neon_partial_solve_wit_53_pure;try left;k_intro;k_pure. Qed.
Print Assumptions proof_of_test_neon_partial_solve_wit_53_pure.
