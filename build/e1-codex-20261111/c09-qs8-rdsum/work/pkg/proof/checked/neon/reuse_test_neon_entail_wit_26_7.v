From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
Require Import KernelFacts KernelMemoryFacts NeonInitFacts NeonControlFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem IntArray.full UIntArray.full e1_prefix e1_v32 e1_zero.
Require Import NeonR53Facts.
Lemma proof_of_test_neon_entail_wit_26_7 : test_neon_entail_wit_26_7.
Proof. unfold test_neon_entail_wit_26_7;left;intros.
Exists b1_2 b2_2 b4_2.
entailer_with ltac:(intuition lia).
Qed.
Print Assumptions proof_of_test_neon_entail_wit_26_7.
