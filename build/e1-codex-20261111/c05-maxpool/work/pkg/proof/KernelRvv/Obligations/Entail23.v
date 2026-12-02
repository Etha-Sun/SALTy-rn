From KernelRvv Require Import kernel_goal Tactics.
From MaxPool Require Import KernelFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_rvv_entail_wit_23 : test_rvv_entail_wit_23.
Proof. unfold test_rvv_entail_wit_23;left;k_intro;
 unfold mp_final_partial,mp_output_cursor;rewrite mp_write_zero;
 entailer_with ltac:(first[assumption|lia]). Qed.
Print Assumptions proof_of_test_rvv_entail_wit_23.
