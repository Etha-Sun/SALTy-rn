From KernelNeon Require Import kernel_goal Tactics.
From MaxPool Require Import ReadCell.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_1 : test_neon_entail_wit_1.
Proof. unfold test_neon_entail_wit_1;right;k_intro;unfold mp_input_mem.
match goal with H:mp_params_present ?F ?p ?q ?lo ?hi |- _=>
 pose proof H as HH;destruct HH as[Hmin[Hmax[Em Ex]]];rewrite(mp_data_pop F p Hmin),Em
 end;entailer!.
 Qed.
Print Assumptions proof_of_test_neon_entail_wit_1.
