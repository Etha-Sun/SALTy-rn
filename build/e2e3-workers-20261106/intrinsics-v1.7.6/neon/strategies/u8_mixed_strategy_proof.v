Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From u8_mixed Require Import u8_mixed_strategy_goal.
From NeonLib Require Import NeonLib NeonLibFacts NeonMixedU8.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma u8_mixed_strategy1_correctness : u8_mixed_strategy1.
Proof.
  pre_process_default. Intros. subst s. unfold u8_some_all in *. sep_apply UCharArray.full_to_mixed_full. entailer!.
Qed.

Lemma u8_mixed_strategy2_correctness : u8_mixed_strategy2.
Proof.
  pre_process_default. Intros. subst s. unfold u8_some_all in *. sep_apply UCharArray.mixed_full_to_full. entailer!.
Qed.

Lemma u8_mixed_strategy3_correctness : u8_mixed_strategy3.
Proof.
  pre_process_default. Intros. subst s n. unfold u8_some_pre in *.
  prop_apply UCharArray.full_Zlength. Intros.
  sep_apply UCharArray.full_to_mixed_full.
  sep_apply UCharArray.undef_full_to_mixed_full.
  pose proof (UCharArray.mixed_full_merge_to_mixed_full p m (m + u) (map (@Some Z) l) (repeat (@None Z) (Z.to_nat u))) as H1.
  replace (m + u - m) with u in H1 by lia.
  pose proof (Zlength_nonneg l) as Hnn.
  assert (H2 : 0 <= m <= m + u) by lia. specialize (H1 H2).
  unfold some_pre. unfold StoreUCharAsElement.sizeA in H1. sep_apply H1. entailer!.
Qed.

Lemma u8_mixed_strategy4_correctness : u8_mixed_strategy4.
Proof.
  pre_process_default. Intros. subst s n. unfold u8_some_pre in *.
  prop_apply UCharArray.mixed_full_Zlength. Intros.
  rewrite Zlength_some_pre in H0 by lia.
  assert (Hl : Zlength l = m) by lia.
  pose proof (Zlength_nonneg l) as Hnn.
  assert (HB : Zlength (repeat (@None Z) (Z.to_nat u)) = u) by (rewrite Zlength_correct, repeat_length; lia).
  assert (HA : Zlength (map (@Some Z) l) = m) by (rewrite Zlength_correct, length_map, <- Zlength_correct; lia).
  pose proof (UCharArray.mixed_full_split_to_mixed_full p m (m + u) (some_pre l u)) as H1.
  assert (H2 : 0 <= m <= m + u) by lia. specialize (H1 H2).
  assert (E1 : sublist 0 m (some_pre l u) = map (@Some Z) l).
  { unfold some_pre. rewrite sublist_split_app_l by lia. apply sublist_self. lia. }
  assert (E2 : sublist m (m + u) (some_pre l u) = repeat (@None Z) (Z.to_nat u)).
  { unfold some_pre. rewrite (sublist_split_app_r m (m + u) m) by lia.
    replace (m - m) with 0 by lia. replace (m + u - m) with u by lia. apply sublist_self. lia. }
  rewrite E1, E2 in H1. replace (m + u - m) with u in H1 by lia.
  sep_apply H1.
  sep_apply (UCharArray.mixed_full_to_full p m l).
  sep_apply (UCharArray.mixed_full_to_undef_full (p + m * StoreUCharAsElement.sizeA) u (repeat (@None Z) (Z.to_nat u))).
  unfold StoreUCharAsElement.sizeA. entailer!.
Qed.

