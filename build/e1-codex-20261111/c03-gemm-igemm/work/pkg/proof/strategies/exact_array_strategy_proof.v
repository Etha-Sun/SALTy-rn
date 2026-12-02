Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From C03Memory Require Import exact_array_strategy_goal.
From NeonLib Require Import NeonLib NeonLibFacts.
Import Snaive_C_Rules64.

Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma exact_array_strategy1_correctness : exact_array_strategy1.
Proof. pre_process_default. Intros_p H. subst l2. cancel. Qed.
Lemma exact_array_strategy2_correctness : exact_array_strategy2.
Proof. pre_process_default. Qed.
Lemma exact_array_strategy3_correctness : exact_array_strategy3.
Proof. pre_process_default. sep_apply (UIntArray.full_to_undef_full p n l). cancel. Qed.
Lemma exact_array_strategy4_correctness : exact_array_strategy4.
Proof. pre_process_default. sep_apply (FloatArray.full_to_undef_full p n l). cancel. Qed.
Lemma exact_array_strategy5_correctness : exact_array_strategy5.
Proof. pre_process_default. Intros_p H. subst l. rewrite FloatArray.full_empty. entailer!. Qed.
Lemma exact_array_strategy6_correctness : exact_array_strategy6.
Proof. pre_process_default. rewrite FloatArray.undef_full_empty. entailer!. Qed.
Lemma exact_array_strategy7_correctness : exact_array_strategy7.
Proof. pre_process_default. prop_apply (FloatArray.full_Zlength p 0 l). Intros. assert (l=nil) by (destruct l; [reflexivity|simpl in H;rewrite Zlength_cons in H;pose proof (Zlength_nonneg l);lia]). subst l. rewrite FloatArray.full_empty. entailer!. Qed.
Lemma exact_array_strategy8_correctness : exact_array_strategy8.
Proof. pre_process_default. Qed.

Lemma exact_array_strategy9_correctness : exact_array_strategy9.
Proof. pre_process_default. Intros_p H. subst l2. cancel. Qed.
Lemma exact_array_strategy10_correctness : exact_array_strategy10.
Proof. pre_process_default. Qed.

Lemma exact_array_strategy11_correctness : exact_array_strategy11.
Proof. pre_process_default. Intros_p H. subst q. cancel. Qed.

Lemma exact_array_strategy12_correctness : exact_array_strategy12.
Proof. pre_process_default. Intros_p H. subst y. cancel. Qed.

Lemma exact_array_strategy13_correctness : exact_array_strategy13.
Proof.
  pre_process_default. Intros. subst s n.
  prop_apply FloatArray.full_Zlength. Intros.
  sep_apply FloatArray.full_to_mixed_full.
  sep_apply FloatArray.undef_full_to_mixed_full.
  pose proof (FloatArray.mixed_full_merge_to_mixed_full p m (m + u) (map (@Some fp32) l) (repeat (@None fp32) (Z.to_nat u))) as H1.
  replace (m + u - m) with u in H1 by lia.
  pose proof (Zlength_nonneg l) as Hnn.
  assert (H2 : 0 <= m <= m + u) by lia. specialize (H1 H2).
  unfold some_pre. unfold StoreFloatAsElement.sizeA in H1.
  rewrite sizeof_float in H1. replace (p + m * 4) with (p + 4 * m) in H1 by lia.
  sep_apply H1. entailer!.
Qed.

Lemma exact_array_strategy14_correctness : exact_array_strategy14.
Proof.
  pre_process_default. Intros. subst s n.
  prop_apply FloatArray.mixed_full_Zlength. Intros.
  rewrite Zlength_some_pre in H0 by lia.
  assert (Hl : Zlength l = m) by lia.
  pose proof (Zlength_nonneg l) as Hnn.
  assert (HB : Zlength (repeat (@None fp32) (Z.to_nat u)) = u) by (rewrite Zlength_correct, repeat_length; lia).
  assert (HA : Zlength (map (@Some fp32) l) = m) by (rewrite Zlength_correct, length_map, <- Zlength_correct; lia).
  pose proof (FloatArray.mixed_full_split_to_mixed_full p m (m + u) (some_pre l u)) as H1.
  assert (H2 : 0 <= m <= m + u) by lia. specialize (H1 H2).
  assert (E1 : sublist 0 m (some_pre l u) = map (@Some fp32) l).
  { unfold some_pre. rewrite sublist_split_app_l by lia. apply sublist_self. lia. }
  assert (E2 : sublist m (m + u) (some_pre l u) = repeat (@None fp32) (Z.to_nat u)).
  { unfold some_pre. rewrite (sublist_split_app_r m (m + u) m) by lia.
    replace (m - m) with 0 by lia. replace (m + u - m) with u by lia. apply sublist_self. lia. }
  rewrite E1, E2 in H1. replace (m + u - m) with u in H1 by lia.
  sep_apply H1.
  sep_apply (FloatArray.mixed_full_to_full p m l).
  sep_apply (FloatArray.mixed_full_to_undef_full (p + m * StoreFloatAsElement.sizeA) u (repeat (@None fp32) (Z.to_nat u))).
  unfold StoreFloatAsElement.sizeA. repeat rewrite sizeof_float in *.
  replace (p + m * 4) with (p + 4 * m) by lia. entailer!.
Qed.

Lemma exact_array_strategy15_correctness : exact_array_strategy15.
Proof. pre_process_default. Intros_p H. subst s2. cancel. Qed.

Module CheckedExact <: exact_array_Strategy_Correct.
 Definition exact_array_strategy1_correctness := exact_array_strategy1_correctness.
 Definition exact_array_strategy2_correctness := exact_array_strategy2_correctness.
 Definition exact_array_strategy3_correctness := exact_array_strategy3_correctness.
 Definition exact_array_strategy4_correctness := exact_array_strategy4_correctness.
 Definition exact_array_strategy5_correctness := exact_array_strategy5_correctness.
 Definition exact_array_strategy6_correctness := exact_array_strategy6_correctness.
 Definition exact_array_strategy7_correctness := exact_array_strategy7_correctness.
 Definition exact_array_strategy8_correctness := exact_array_strategy8_correctness.
 Definition exact_array_strategy9_correctness := exact_array_strategy9_correctness.
 Definition exact_array_strategy10_correctness := exact_array_strategy10_correctness.
 Definition exact_array_strategy11_correctness := exact_array_strategy11_correctness.
 Definition exact_array_strategy12_correctness := exact_array_strategy12_correctness.
 Definition exact_array_strategy13_correctness := exact_array_strategy13_correctness.
 Definition exact_array_strategy14_correctness := exact_array_strategy14_correctness.
 Definition exact_array_strategy15_correctness := exact_array_strategy15_correctness.
End CheckedExact.
Set Printing All.
Print Assumptions CheckedExact.exact_array_strategy1_correctness.
Print Assumptions CheckedExact.exact_array_strategy2_correctness.
Print Assumptions CheckedExact.exact_array_strategy3_correctness.
Print Assumptions CheckedExact.exact_array_strategy4_correctness.
Print Assumptions CheckedExact.exact_array_strategy5_correctness.
Print Assumptions CheckedExact.exact_array_strategy6_correctness.
Print Assumptions CheckedExact.exact_array_strategy7_correctness.
Print Assumptions CheckedExact.exact_array_strategy8_correctness.
Print Assumptions CheckedExact.exact_array_strategy9_correctness.
Print Assumptions CheckedExact.exact_array_strategy10_correctness.

Print Assumptions CheckedExact.exact_array_strategy11_correctness.

Print Assumptions CheckedExact.exact_array_strategy12_correctness.

Print Assumptions CheckedExact.exact_array_strategy13_correctness.
Print Assumptions CheckedExact.exact_array_strategy14_correctness.
Print Assumptions CheckedExact.exact_array_strategy15_correctness.
