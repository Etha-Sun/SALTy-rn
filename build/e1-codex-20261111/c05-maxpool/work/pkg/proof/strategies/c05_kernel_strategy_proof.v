From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import SeparationLogic.
From c05_kernel Require Import c05_kernel_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma c05_kernel_strategy1_correctness : c05_kernel_strategy1.
Proof.
 unfold c05_kernel_strategy1;pre_process_default.
 sep_apply UIntArray.full_to_undef_full;entailer!.
Qed.
Print Assumptions c05_kernel_strategy1_correctness.
