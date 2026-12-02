From KernelRvv Require Import kernel_goal Tactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_entail_wit_17 : test_rvv_entail_wit_17.
Proof. unfold test_rvv_entail_wit_17;k_intro;Exists V_2;entailer_with ltac:(first[assumption|lia]). Qed.
Print Assumptions proof_of_test_rvv_entail_wit_17.
