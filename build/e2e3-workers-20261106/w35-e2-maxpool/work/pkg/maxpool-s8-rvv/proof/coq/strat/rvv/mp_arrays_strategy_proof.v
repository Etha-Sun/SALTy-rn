Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
From MpStrat Require Import mp_arrays_strategy_goal.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Module CheckedMpArrays : mp_arrays_Strategy_Correct.

Lemma mp_arrays_strategy1_correctness : mp_arrays_strategy1.
Proof.
  pre_process_default.
  sep_apply (CharArray.full_to_undef_full p n l). cancel.
Qed.

Lemma mp_arrays_strategy2_correctness : mp_arrays_strategy2.
Proof.
  pre_process_default.
  sep_apply (UCharArray.full_to_undef_full p n l). cancel.
Qed.

End CheckedMpArrays.
Include CheckedMpArrays.
Print Assumptions CheckedMpArrays.mp_arrays_strategy1_correctness.
Print Assumptions CheckedMpArrays.mp_arrays_strategy2_correctness.
