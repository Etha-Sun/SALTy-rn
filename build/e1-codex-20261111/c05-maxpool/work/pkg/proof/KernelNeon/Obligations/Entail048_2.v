From KernelNeon Require Import kernel_goal Tactics TableFacts.
From MaxPool Require Import MemoryFacts KernelFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_48_2 : test_neon_entail_wit_48_2.
Proof. unfold test_neon_entail_wit_48_2;left;k_intro;rename g_2 into g;Exists g.
 assert(Hrem:k=kernel_elements_pre-9*(g+1))by
 (match goal with Hk:k=mp_k_after kernel_elements_pre g |- _=>unfold mp_k_after in Hk;lia end).
 pose proof(c05_group_read_skip input kernel_elements_pre(g+1)1 ltac:(lia)ltac:(lia))as Enext.
 change(mp_table_read_cursor input kernel_elements_pre(g+1)2=mp_table_read_cursor input kernel_elements_pre(g+1)1)in Enext.
 rewrite Enext,(c05_group_selected_alias PT input kernel_elements_pre(g+1)1)by lia.
 rewrite c05_group_row_zero in *.
 entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_48_2.
