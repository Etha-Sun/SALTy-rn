From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma prefix_to_mixed : forall p m u l, 0<=u ->
 FloatArray.full p m l ** FloatArray.undef_full (p+4*m) u |--
 FloatArray.mixed_full p (m+u) (some_pre l u).
Proof.

  intros p m u l Hu.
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
Lemma mixed_to_prefix : forall p m u l, 0<=u ->
 FloatArray.mixed_full p (m+u) (some_pre l u) |--
 FloatArray.full p m l ** FloatArray.undef_full (p+4*m) u.
Proof.

  intros p m u l Hu.
  prop_apply FloatArray.mixed_full_Zlength. Intros_p HLen.
  rewrite Zlength_some_pre in HLen by lia.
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
Lemma full_undef_as_mixed : forall p m u n l,
 0<=u -> n=m+u ->
 FloatArray.full p m l ** FloatArray.undef_full (p+4*m) u |--
 FloatArray.mixed_full p n (some_pre l u).
Proof. intros;subst n;apply prefix_to_mixed;assumption. Qed.
Lemma mixed_as_full_undef : forall p m u n l,
 0<=u -> n=m+u ->
 FloatArray.mixed_full p n (some_pre l u) |--
 FloatArray.full p m l ** FloatArray.undef_full (p+4*m) u.
Proof. intros;subst n;apply mixed_to_prefix;assumption. Qed.
Set Printing All.
Print Assumptions prefix_to_mixed.
Print Assumptions mixed_to_prefix.
Print Assumptions full_undef_as_mixed.
Print Assumptions mixed_as_full_undef.
