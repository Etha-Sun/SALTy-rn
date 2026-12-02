From KernelNeon Require Import kernel_goal Tactics.
From MaxPool Require Import ReadCell.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_2 : test_neon_entail_wit_2.
Proof. unfold test_neon_entail_wit_2;right;k_intro;unfold mp_input_mem.
match goal with H:mp_params_present ?F ?p ?q ?lo ?hi |- _=>
 pose proof H as HH;destruct HH as[Hmin[Hmax[Em Ex]]];
 pose proof(mp_data_pop F p Hmin)as Ep;rewrite Em in Ep;
 sep_apply(proj2 Ep);rewrite(mp_data_pop F q Hmax),Ex
 end;entailer!. Qed.
Print Assumptions proof_of_test_neon_entail_wit_2.
