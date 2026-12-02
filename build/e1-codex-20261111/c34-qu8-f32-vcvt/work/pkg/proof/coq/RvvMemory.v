From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From AUXLib Require Import ListLib.
From C34 Require Import Model RvvLists.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma join_output_prefix : forall p k n X zp sc,
  0 <= k -> 0 <= n -> k+n <= Zlength X ->
  FloatArray.full p k (cvt_values k X zp sc) **
  FloatArray.full (p+k*4) n (cvt_values n (sublist k (Zlength X) X) zp sc)
  |-- FloatArray.full p (k+n) (cvt_values (k+n) X zp sc).
Proof.
  intros p k n X zp sc Hk Hn HX.
  pose proof (FloatArray.full_merge_to_full p k (k+n)
    (cvt_values k X zp sc) (cvt_values n (sublist k (Zlength X) X) zp sc) ltac:(lia)) as Hmerge.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in Hmerge.
  replace (k+n-k) with n in Hmerge by lia.
  rewrite cvt_values_append in Hmerge by lia. exact Hmerge.
Qed.
Print Assumptions join_output_prefix.
