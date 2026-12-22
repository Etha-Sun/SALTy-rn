From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From C27 Require Import Model Numeric.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma merge_lrelu_output : forall p c X k m,
  0 <= k <= m -> m <= Zlength X ->
  FloatArray.full p k (lrelu_values c (sublist 0 k X)) **
  FloatArray.full (p+k*4) (m-k) (lrelu_values c (sublist k m X)) |--
  FloatArray.full p m (lrelu_values c (sublist 0 m X)).
Proof.
  intros p c X k m Hk Hm.
  pose proof (FloatArray.full_merge_to_full p k m
    (lrelu_values c (sublist 0 k X)) (lrelu_values c (sublist k m X)) Hk) as H.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in H.
  rewrite lrelu_split in H by lia. exact H.
Qed.

Lemma forget_overlap_tail : forall p i n k l,
  0 <= k <= i -> i <= n ->
  FloatArray.full p i l ** FloatArray.undef_full (p+i*4) (n-i) |--
  FloatArray.undef_full (p+k*4) (n-k) **
  FloatArray.full p k (sublist 0 k l).
Proof.
  intros p i n k l Hk Hin.
  sep_apply (FloatArray.full_split_to_full p k i l Hk).
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size].
  sep_apply (FloatArray.full_to_undef_full (p+k*4) (i-k) (sublist k i l)).
  replace (p+i*4) with ((p+k*4)+(i-k)*4) by lia.
  replace (n-i) with ((n-k)-(i-k)) by lia.
  pose proof (FloatArray.undef_full_merge_to_undef_full (p+k*4) (i-k) (n-k) ltac:(lia)) as Hmerge.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in Hmerge.
  sep_apply Hmerge.
  cancel.
Qed.

Lemma merge_lrelu_blocks : forall p c X k v,
  0 <= k -> 0 <= v -> k+v <= Zlength X ->
  FloatArray.full p k (lrelu_values c (sublist 0 k X)) **
  FloatArray.full (p+k*4) v (lrelu_values c (sublist k (k+v) X)) |--
  FloatArray.full p (k+v) (lrelu_values c (sublist 0 (k+v) X)).
Proof.
  intros. replace v with (k+v-k) at 1 by lia.
  apply merge_lrelu_output; lia.
Qed.

Lemma forget_overlap_tail_v : forall p i n v l,
  0 <= n-v <= i -> i <= n ->
  FloatArray.full p i l ** FloatArray.undef_full (p+i*4) (n-i) |--
  FloatArray.undef_full (p+(n-v)*4) v **
  FloatArray.full p (n-v) (sublist 0 (n-v) l).
Proof.
  intros p i n v l Hk Hi.
  pose proof (forget_overlap_tail p i n (n-v) l Hk Hi) as H.
  replace (n-(n-v)) with v in H by lia. exact H.
Qed.

Lemma split_undef_at : forall p total v q rest,
  0 <= v <= total -> q = p+v*4 -> rest = total-v ->
  FloatArray.undef_full p total |--
  FloatArray.undef_full p v ** FloatArray.undef_full q rest.
Proof.
  intros p total v q rest Hv Hq Hr. subst q rest.
  pose proof (FloatArray.undef_full_split_to_undef_full p v total Hv) as H.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in H. exact H.
Qed.
