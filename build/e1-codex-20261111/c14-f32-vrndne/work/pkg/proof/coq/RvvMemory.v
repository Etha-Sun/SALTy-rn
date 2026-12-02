From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From AUXLib Require Import ListLib.
From C14 Require Import RvvLane RvvLists.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma join_input_prefix : forall p k total X,
  0 <= k <= total -> Zlength X = total ->
  FloatArray.full p k (sublist 0 k X) **
  FloatArray.full (p+k*4) (total-k) (sublist k total X)
  |-- FloatArray.full p total X.
Proof.
  intros p k total X Hk HX.
  pose proof (FloatArray.full_merge_to_full p k total
    (sublist 0 k X) (sublist k total X) Hk) as Hmerge.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in Hmerge.
  eapply derivable1_trans; [exact Hmerge |].
  rewrite <- sublist_split by lia.
  rewrite sublist_self by lia. apply derivable1_refl.
Qed.

Lemma advance_input_prefix : forall p k total v X,
  0 <= k -> 0 <= v -> k+v <= total -> Zlength X = total ->
  FloatArray.full p k (sublist 0 k X) **
  FloatArray.full (p+k*4) (total-k) (sublist k total X)
  |-- FloatArray.full p (k+v) (sublist 0 (k+v) X) **
      FloatArray.full (p+(k+v)*4) (total-(k+v)) (sublist (k+v) total X).
Proof.
  intros p k total v X Hk Hv Hkv HX.
  eapply derivable1_trans.
  - apply join_input_prefix; auto; lia.
  - pose proof (FloatArray.full_split_to_full p (k+v) total X ltac:(lia)) as Hsplit.
    cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in Hsplit.
    exact Hsplit.
Qed.


Lemma join_output_prefix : forall p k n X,
  0 <= k -> 0 <= n -> k+n <= Zlength X ->
  FloatArray.full p k (rnd_rvv_values k X) **
  FloatArray.full (p+k*4) n (rnd_rvv_values n (sublist k (Zlength X) X))
  |-- FloatArray.full p (k+n) (rnd_rvv_values (k+n) X).
Proof.
  intros p k n X Hk Hn HX.
  pose proof (FloatArray.full_merge_to_full p k (k+n)
    (rnd_rvv_values k X) (rnd_rvv_values n (sublist k (Zlength X) X)) ltac:(lia)) as Hmerge.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in Hmerge.
  replace (k+n-k) with n in Hmerge by lia.
  rewrite rnd_values_append in Hmerge by lia. exact Hmerge.
Qed.

