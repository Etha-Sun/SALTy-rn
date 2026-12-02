Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From UBrStrat Require Import ubr_strategy_goal.
Import Snaive_C_Rules64.
Require Import PreluSpec.UCharFacts.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Module CheckedUbr : ubr_Strategy_Correct.

Lemma ubr_strategy4_correctness : ubr_strategy4.
Proof.
  pre_process_default.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma ubr_strategy6_correctness : ubr_strategy6.
Proof.
  pre_process_default.
  prop_apply (UCharArray.full_Zlength p n l1).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite <- H.
    apply Zlength_nonneg.
Qed.

Lemma ubr_strategy7_correctness : ubr_strategy7.
Proof.
  pre_process_default.
  subst n.
  Intros_p H.
  subst l.
  rewrite UCharArray.full_empty.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    reflexivity.
Qed.

Lemma ubr_strategy14_correctness : ubr_strategy14.
Proof.
  pre_process_default.
  subst n2.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma ubr_strategy18_correctness : ubr_strategy18.
Proof.
  pre_process_default.
  prop_apply (uchar_full_range p n l).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assumption.
Qed.

Lemma ubr_strategy13_correctness : ubr_strategy13.
Proof.
  pre_process_default.
  subst q.
  pose proof (UCharArray.full_merge_to_full p n1 (n1 + n2) l1 l2) as Hm.
  replace (n1 + n2 - n1) with n2 in Hm by lia.
  rewrite !sizeof_uchar, !Z.mul_1_r in Hm.
  sep_apply_l_atomic Hm.
  - dump_pre_spatial.
    lia.
  - cancel.
    Intros_r l.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma ubr_strategy15_correctness : ubr_strategy15.
Proof.
  pre_process_default.
  prop_apply (UCharArray.full_Zlength p n l).
  Intros.
  sep_apply_l_atomic (UCharArray.full_split_to_full p (q - p) n l).
  - dump_pre_spatial.
    lia.
  - sep_apply_l_atomic (UCharArray.full_split_to_full (p + (q - p) * sizeof(UCHAR)) m (n - (q - p)) (sublist (q - p) n l)).
    + dump_pre_spatial.
      lia.
    + rewrite sublist_sublist_gen by lia.
      rewrite sublist_sublist_gen by lia.
      replace (q - p + 0) with (q - p) by lia.
      replace (q - p + (n - (q - p))) with n by lia.
      rewrite !sizeof_uchar, !Z.mul_1_r.
      replace (p + (q - p)) with q by lia.
      replace (n - (q - p) - m) with (p + n - (q + m)) by lia.
      cancel.
      Intros_r l2.
      apply_sepcon_adjoint.
      entailer!.
Qed.

End CheckedUbr.
Include CheckedUbr.
