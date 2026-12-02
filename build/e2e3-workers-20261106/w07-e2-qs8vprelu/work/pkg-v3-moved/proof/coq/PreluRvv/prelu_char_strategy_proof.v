Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From PreluRvv Require Import prelu_char_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Module CheckedPreluChar : prelu_char_Strategy_Correct.

Lemma prelu_char_strategy4_correctness : prelu_char_strategy4.
Proof.
  pre_process_default.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma prelu_char_strategy6_correctness : prelu_char_strategy6.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength p n l1).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite <- H.
    apply Zlength_nonneg.
Qed.

Lemma prelu_char_strategy7_correctness : prelu_char_strategy7.
Proof.
  pre_process_default.
  subst n.
  Intros_p H.
  subst l.
  rewrite CharArray.full_empty.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    reflexivity.
Qed.

Lemma prelu_char_strategy14_correctness : prelu_char_strategy14.
Proof.
  pre_process_default.
  subst n2.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma prelu_char_strategy12_correctness : prelu_char_strategy12.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (CharArray.full_split_to_full p (n - m) n l).
  - dump_pre_spatial.
    lia.
  - replace (n - (n - m)) with m by lia.
    cancel.
    Intros_r l2.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma prelu_char_strategy13_correctness : prelu_char_strategy13.
Proof.
  pre_process_default.
  subst q.
  replace n2 with (n - n1) by lia.
  sep_apply_l_atomic (CharArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial.
    lia.
  - cancel.
    Intros_r l.
    apply_sepcon_adjoint.
    entailer!.
Qed.

End CheckedPreluChar.
Include CheckedPreluChar.
Print Assumptions CheckedPreluChar.prelu_char_strategy12_correctness.
