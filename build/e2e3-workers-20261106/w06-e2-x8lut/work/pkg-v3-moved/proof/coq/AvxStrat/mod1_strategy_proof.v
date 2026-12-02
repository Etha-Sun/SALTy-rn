Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From AvxStrat Require Import mod1_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Module CheckedMod1 : mod1_Strategy_Correct.
Lemma mod1_strategy1_correctness : mod1_strategy1.
Proof.
  pre_process_default.
  rewrite Z.rem_1_r.
  entailer!.
Qed.
End CheckedMod1.
Include CheckedMod1.
Print Assumptions CheckedMod1.mod1_strategy1_correctness.
