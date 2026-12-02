From KernelNeon Require Import kernel_goal Tactics TableFacts.
From MaxPool Require Import MemoryFacts WordFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_13_2 : test_neon_entail_wit_13_2.
Proof. unfold test_neon_entail_wit_13_2;left;k_intro.
 pose proof(c05_read_skip input kernel_elements_pre 4 ltac:(lia)ltac:(lia))as Enext.
 change(mp_table_read_cursor input kernel_elements_pre 0 5=mp_table_read_cursor input kernel_elements_pre 0 4)in Enext.
 rewrite Enext,(c05_selected_alias PT input kernel_elements_pre 4) by lia.
 rewrite c05_row_zero in *.
 entailer_with ltac:(first[assumption|lia]).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_13_2.
