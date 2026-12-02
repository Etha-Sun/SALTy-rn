Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From RsumStrategies Require Import rsum_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma rsum_strategy1_correctness : rsum_strategy1.
Proof.
  pre_process_default.
  apply UCharArray.full_to_undef_full.
Qed.

Lemma rsum_strategy2_correctness : rsum_strategy2.
Proof.
  pre_process_default.
  apply UShortArray.full_to_undef_full.
Qed.

Lemma rsum_strategy3_correctness : rsum_strategy3.
Proof.
  pre_process_default.
  apply UIntArray.full_to_undef_full.
Qed.

Print Assumptions rsum_strategy1_correctness.
Print Assumptions rsum_strategy2_correctness.
Print Assumptions rsum_strategy3_correctness.
