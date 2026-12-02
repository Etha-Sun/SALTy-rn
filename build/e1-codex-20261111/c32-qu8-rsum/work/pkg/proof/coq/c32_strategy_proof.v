Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From C32Strategies Require Import c32_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma c32_strategy1_correctness : c32_strategy1.
Proof. unfold c32_strategy1; pre_process; entailer!; apply UShortArray.full_to_undef_full. Qed.

Lemma c32_strategy2_correctness : c32_strategy2.
Proof. unfold c32_strategy2; pre_process; entailer!; apply UIntArray.full_to_undef_full. Qed.

Lemma c32_strategy3_correctness : c32_strategy3.
Proof. unfold c32_strategy3; pre_process; entailer!; apply UCharArray.full_to_undef_full. Qed.

Lemma c32_strategy4_correctness : c32_strategy4.
Proof. unfold c32_strategy4;pre_process;subst;entailer!. Qed.
