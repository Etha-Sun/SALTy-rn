From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib NeonLibLengths NeonLibV16Facts.
Require Import NeonControlFacts NeonMemoryFacts NeonKernelFacts NeonGroupFacts NeonWindowFacts NeonOutputFacts NeonTailFacts NeonChainFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_inputs e1_zero UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
Lemma proof_of_test_neon_entail_wit_32_4 : test_neon_entail_wit_32_4.
Proof. unfold test_neon_entail_wit_32_4; intros; pre_process; entailer_with ltac:(lia). Qed.
Print Assumptions proof_of_test_neon_entail_wit_32_4.
