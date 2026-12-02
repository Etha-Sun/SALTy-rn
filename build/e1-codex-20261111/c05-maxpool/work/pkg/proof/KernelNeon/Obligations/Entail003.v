From KernelNeon Require Import kernel_goal Tactics.
From MaxPool Require Import ReadCell.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_3 : test_neon_entail_wit_3.
Proof. unfold test_neon_entail_wit_3;right;k_intro;unfold mp_input_mem.
match goal with H:mp_params_present ?F ?p ?q ?lo ?hi |- _=>
 pose proof H as HH;destruct HH as[Hmin[Hmax[Em Ex]]];
 pose proof(mp_data_pop F q Hmax)as Eq;rewrite Ex in Eq;
 sep_apply(proj2 Eq)
 end;entailer!. Qed.
Print Assumptions proof_of_test_neon_entail_wit_3.
