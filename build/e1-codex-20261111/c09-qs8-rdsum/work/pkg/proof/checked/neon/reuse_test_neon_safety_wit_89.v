From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelMemoryFacts NeonControlFacts NeonPointerFacts NeonIterationFacts NeonKernelFacts NeonGroupFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_inputs e1_zero UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
Lemma proof_of_test_neon_safety_wit_89 : test_neon_safety_wit_89.
Proof. unfold test_neon_safety_wit_89;intros.
pose proof(e1_ceil252_bounds r ltac:(lia));entailer_with ltac:(lia).
Qed.
Print Assumptions proof_of_test_neon_safety_wit_89.
