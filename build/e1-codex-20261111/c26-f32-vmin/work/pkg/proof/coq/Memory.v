From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma input_to_mixed : forall p n X,
  0 <= n -> Zlength X = n ->
  FloatArray.full p n X ** FloatArray.undef_full (p+n*4) 3
  |-- FloatArray.mixed_full p (n+3) (some_pre X 3).
Proof.
  intros p n X Hn HX.
  sep_apply FloatArray.full_to_mixed_full.
  sep_apply FloatArray.undef_full_to_mixed_full.
  pose proof (FloatArray.mixed_full_merge_to_mixed_full p n (n+3)
    (map (@Some fp32) X) (repeat (@None fp32) 3)) as H.
  replace (n+3-n) with 3 in H by lia. specialize (H ltac:(lia)).
  unfold StoreFloatAsElement.sizeA in H. unfold some_pre. sep_apply H. entailer!.
Qed.

Lemma mixed_to_input : forall p n X,
  0 <= n -> Zlength X = n ->
  FloatArray.mixed_full p (n+3) (some_pre X 3)
  |-- FloatArray.full p n X ** FloatArray.undef_full (p+n*4) 3.
Proof.
  intros p n X Hn HX.
  pose proof (FloatArray.mixed_full_split_to_mixed_full p n (n+3) (some_pre X 3) ltac:(lia)) as H.
  assert (HA : Zlength (map (@Some fp32) X) = n) by (rewrite Zlength_correct, length_map, <- Zlength_correct; lia).
  assert (HB : Zlength (repeat (@None fp32) 3) = 3) by reflexivity.
  assert (E1 : sublist 0 n (some_pre X 3) = map (@Some fp32) X).
  { unfold some_pre. rewrite sublist_split_app_l by lia. apply sublist_self. lia. }
  assert (E2 : sublist n (n+3) (some_pre X 3) = repeat (@None fp32) 3).
  { unfold some_pre. rewrite (sublist_split_app_r n (n+3) n) by lia.
    replace (n-n) with 0 by lia. replace (n+3-n) with 3 by lia. apply sublist_self. lia. }
  rewrite E1, E2 in H. replace (n+3-n) with 3 in H by lia.
  sep_apply H. sep_apply (FloatArray.mixed_full_to_full p n X).
  sep_apply (FloatArray.mixed_full_to_undef_full (p+n*4) 3 (repeat (@None fp32) 3)).
  entailer!.
Qed.

Lemma merge_output : forall p k n Y B,
  0 <= k -> 0 <= n ->
  FloatArray.full p k Y ** FloatArray.full (p+k*4) n B
  |-- FloatArray.full p (k+n) (Y++B).
Proof.
  intros p k n Y B Hk Hn.
  pose proof (FloatArray.full_merge_to_full p k (k+n) Y B ltac:(lia)) as H.
  replace (k+n-k) with n in H by lia. exact H.
Qed.

Lemma aligned_tail_cases : forall b,
  0 <= b < 16 -> Z.rem b 4 = 0 -> b=0 \/ b=4 \/ b=8 \/ b=12.
Proof. intros b Hb Hr. pose proof (Z.quot_rem b 4 ltac:(lia)). lia. Qed.

From C26 Require Import KernelModel.
Lemma join_output_prefix : forall arm p k n X B,
 0 <= k -> 0 <= n -> k+n <= Zlength X -> k+n <= Zlength B ->
 FloatArray.full p k (neon_min_values arm k X B) **
 FloatArray.full (p+k*4) n (neon_min_values arm n (sublist k (Zlength X) X) (sublist k (Zlength B) B))
 |-- FloatArray.full p (k+n) (neon_min_values arm (k+n) X B).
Proof.
 intros arm p k n X B Hk Hn HX HB.
 pose proof (FloatArray.full_merge_to_full p k (k+n)
 (neon_min_values arm k X B) (neon_min_values arm n (sublist k (Zlength X) X) (sublist k (Zlength B) B)) ltac:(lia)) as H.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in H.
 replace (k+n-k) with n in H by lia.
 rewrite neon_min_values_append in H by lia. exact H.
Qed.
Lemma tail2 : forall b, 0<=b<16 -> Z.rem b 4=0 -> Z.land b 8<>0 -> 2<=Z.quot b 4.
Proof.
 intros b Hb Hr Hbit.
 destruct (aligned_tail_cases b Hb Hr) as [E|[E|[E|E]]];subst b;vm_compute in *;intuition discriminate.
Qed.
Lemma tail3 : forall b, 0<=b<16 -> Z.rem b 4=0 -> Z.land b 8<>0 -> Z.land b 4<>0 -> 3<=Z.quot b 4.
Proof.
 intros b Hb Hr Hbit Hbit2.
 destruct (aligned_tail_cases b Hb Hr) as [E|[E|[E|E]]];subst b;vm_compute in *;intuition discriminate.
Qed.

Lemma batch_step : forall b,16<=b -> Z.rem b 4=0 ->
 Z.quot (b-4*4) 4=Z.quot b 4-4 /\ Z.rem (b-4*4) 4=0.
Proof.
 intros b Hb Hr. pose proof (Z.quot_rem b 4 ltac:(lia)) as E.
 replace (b-4*4) with ((Z.quot b 4-4)*4) by lia.
 rewrite Z.quot_mul,Z.rem_mul by lia;auto.
Qed.
