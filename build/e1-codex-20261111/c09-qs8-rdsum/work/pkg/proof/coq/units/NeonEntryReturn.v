From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_1 : test_neon_entail_wit_1.
Proof.
 unfold test_neon_entail_wit_1;right;intros.
 unfold e1_C005,e1_u64 in *.
 rewrite Z.sub_diag,e1_prefix_zero;rewrite sublist_self by lia.
 entailer_with ltac:(lia).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_1.
Lemma proof_of_test_neon_return_wit_1 : test_neon_return_wit_1.
Proof.
 unfold test_neon_return_wit_1;right;intros.
 rewrite Z.sub_0_r,e1_prefix_final;entailer!.
Qed.
Print Assumptions proof_of_test_neon_return_wit_1.
Lemma proof_of_test_neon_return_wit_2 : test_neon_return_wit_2.
Proof.
 unfold test_neon_return_wit_2;right;intros.
 rewrite Z.sub_0_r,e1_prefix_final;entailer!.
Qed.
Print Assumptions proof_of_test_neon_return_wit_2.
