Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From neon_array Require Import neon_array_strategy_goal.
From NeonLib Require Import NeonLib NeonLibFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

(* a zero-length undefined array is empty (QCP library lemma <A>.undef_full_empty) *)
Lemma neon_array_strategy1_correctness : neon_array_strategy1.
Proof.
  pre_process_default. subst n. rewrite FloatArray.undef_full_empty. entailer!.
Qed.

Lemma neon_array_strategy2_correctness : neon_array_strategy2.
Proof.
  pre_process_default. subst n. rewrite UIntArray.undef_full_empty. entailer!.
Qed.

(* ---- FloatArray: all cells defined <-> mixed_full (some_all); prefix form (m defined, u undefined) <-> mixed_full (some_pre) ---- *)
Lemma neon_array_strategy3_correctness : neon_array_strategy3.
Proof.
  pre_process_default. Intros. subst s. sep_apply FloatArray.full_to_mixed_full. entailer!.
Qed.

Lemma neon_array_strategy4_correctness : neon_array_strategy4.
Proof.
  pre_process_default. Intros. subst s. sep_apply FloatArray.mixed_full_to_full. entailer!.
Qed.

Lemma neon_array_strategy5_correctness : neon_array_strategy5.
Proof.
  pre_process_default. Intros. subst s n.
  prop_apply FloatArray.full_Zlength. Intros.
  sep_apply FloatArray.full_to_mixed_full.
  sep_apply FloatArray.undef_full_to_mixed_full.
  pose proof (FloatArray.mixed_full_merge_to_mixed_full p m (m + u) (map (@Some fp32) l) (repeat (@None fp32) (Z.to_nat u))) as H1.
  replace (m + u - m) with u in H1 by lia.
  pose proof (Zlength_nonneg l) as Hnn.
  assert (H2 : 0 <= m <= m + u) by lia. specialize (H1 H2).
  unfold some_pre. unfold StoreFloatAsElement.sizeA in H1. sep_apply H1. entailer!.
Qed.

Lemma neon_array_strategy6_correctness : neon_array_strategy6.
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
  unfold StoreFloatAsElement.sizeA. entailer!.
Qed.

(* ---- UIntArray: all cells defined <-> mixed_full (some_all); prefix form (m defined, u undefined) <-> mixed_full (some_pre) ---- *)
Lemma neon_array_strategy7_correctness : neon_array_strategy7.
Proof.
  pre_process_default. Intros. subst s. sep_apply UIntArray.full_to_mixed_full. entailer!.
Qed.

Lemma neon_array_strategy8_correctness : neon_array_strategy8.
Proof.
  pre_process_default. Intros. subst s. sep_apply UIntArray.mixed_full_to_full. entailer!.
Qed.

Lemma neon_array_strategy9_correctness : neon_array_strategy9.
Proof.
  pre_process_default. Intros. subst s n.
  prop_apply UIntArray.full_Zlength. Intros.
  sep_apply UIntArray.full_to_mixed_full.
  sep_apply UIntArray.undef_full_to_mixed_full.
  pose proof (UIntArray.mixed_full_merge_to_mixed_full p m (m + u) (map (@Some Z) l) (repeat (@None Z) (Z.to_nat u))) as H1.
  replace (m + u - m) with u in H1 by lia.
  pose proof (Zlength_nonneg l) as Hnn.
  assert (H2 : 0 <= m <= m + u) by lia. specialize (H1 H2).
  unfold some_pre. unfold StoreUIntAsElement.sizeA in H1. sep_apply H1. entailer!.
Qed.

Lemma neon_array_strategy10_correctness : neon_array_strategy10.
Proof.
  pre_process_default. Intros. subst s n.
  prop_apply UIntArray.mixed_full_Zlength. Intros.
  rewrite Zlength_some_pre in H0 by lia.
  assert (Hl : Zlength l = m) by lia.
  pose proof (Zlength_nonneg l) as Hnn.
  assert (HB : Zlength (repeat (@None Z) (Z.to_nat u)) = u) by (rewrite Zlength_correct, repeat_length; lia).
  assert (HA : Zlength (map (@Some Z) l) = m) by (rewrite Zlength_correct, length_map, <- Zlength_correct; lia).
  pose proof (UIntArray.mixed_full_split_to_mixed_full p m (m + u) (some_pre l u)) as H1.
  assert (H2 : 0 <= m <= m + u) by lia. specialize (H1 H2).
  assert (E1 : sublist 0 m (some_pre l u) = map (@Some Z) l).
  { unfold some_pre. rewrite sublist_split_app_l by lia. apply sublist_self. lia. }
  assert (E2 : sublist m (m + u) (some_pre l u) = repeat (@None Z) (Z.to_nat u)).
  { unfold some_pre. rewrite (sublist_split_app_r m (m + u) m) by lia.
    replace (m - m) with 0 by lia. replace (m + u - m) with u by lia. apply sublist_self. lia. }
  rewrite E1, E2 in H1. replace (m + u - m) with u in H1 by lia.
  sep_apply H1.
  sep_apply (UIntArray.mixed_full_to_full p m l).
  sep_apply (UIntArray.mixed_full_to_undef_full (p + m * StoreUIntAsElement.sizeA) u (repeat (@None Z) (Z.to_nat u))).
  unfold StoreUIntAsElement.sizeA. entailer!.
Qed.
