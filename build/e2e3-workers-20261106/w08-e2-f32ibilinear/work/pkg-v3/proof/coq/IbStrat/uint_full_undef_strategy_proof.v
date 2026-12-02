Require Import Coq.ZArith.ZArith Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
From IbStrat Require Import uint_full_undef_strategy_goal.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Module CheckedUIntFullUndef : uint_full_undef_Strategy_Correct.

Lemma uint_full_undef_strategy1_correctness : uint_full_undef_strategy1.
Proof.
  pre_process_default. subst.
  sep_apply (UIntArray.full_to_undef_full p n2 l). cancel.
Qed.

End CheckedUIntFullUndef.
Include CheckedUIntFullUndef.
Print Assumptions CheckedUIntFullUndef.uint_full_undef_strategy1_correctness.
