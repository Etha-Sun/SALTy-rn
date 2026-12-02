From KernelNeon Require Import kernel_goal Tactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_return_wit_1 : test_neon_return_wit_1.
Proof.
 unfold test_neon_return_wit_1;left;k_intro;subst.
 unfold mp_pixel_before,mp_complete;rewrite Z.sub_0_r;entailer!.
Qed.
Print Assumptions proof_of_test_neon_return_wit_1.
