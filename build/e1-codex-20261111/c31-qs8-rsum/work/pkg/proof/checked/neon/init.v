From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib.
From Qs8Rsum Require Import Model Math MemoryFacts NeonMath.
From RsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma proof_of_test_neon_entail_wit_1 : test_neon_entail_wit_1.
Proof.
 unfold test_neon_entail_wit_1; right; intros.
 entailer!.
 apply rs_wide_zero; lia.
Qed.
Lemma proof_of_test_neon_entail_wit_2 : test_neon_entail_wit_2.
Proof.
 unfold test_neon_entail_wit_2; right; intros.
 entailer!.
 replace (2048-2048) with 0 by lia. apply rs_narrow_zero.
Qed.
Print Assumptions proof_of_test_neon_entail_wit_1.
Print Assumptions proof_of_test_neon_entail_wit_2.
