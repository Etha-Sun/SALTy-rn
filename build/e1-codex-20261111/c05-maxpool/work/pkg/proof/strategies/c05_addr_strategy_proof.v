From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import SeparationLogic.
From c05_addr Require Import c05_addr_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Lemma c05_addr_strategy1_correctness : c05_addr_strategy1.
Proof.
  unfold c05_addr_strategy1.
  pre_process_default.
  rewrite Z.add_0_r;entailer!.
Qed.
Print Assumptions c05_addr_strategy1_correctness.
