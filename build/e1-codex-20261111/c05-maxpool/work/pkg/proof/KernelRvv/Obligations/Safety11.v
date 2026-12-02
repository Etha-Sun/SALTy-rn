From KernelRvv Require Import kernel_goal Tactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_safety_wit_11 : test_rvv_safety_wit_11.
Proof. unfold test_rvv_safety_wit_11;k_intro;k_pure. Qed.
Print Assumptions proof_of_test_rvv_safety_wit_11.
