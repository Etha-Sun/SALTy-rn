From KernelNeon Require Import kernel_goal Tactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_safety_wit_61 : test_neon_safety_wit_61.
Proof. unfold test_neon_safety_wit_61;k_intro;k_pure. Qed.
Print Assumptions proof_of_test_neon_safety_wit_61.
