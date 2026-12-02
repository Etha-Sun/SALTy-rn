From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
From VektoRvv Require Import RvvModel.
From C29 Require Import ClampSpec.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma c29_merge_output : forall p lo hi k n m X,
 0 <= k -> 0 <= n -> k+n <= m -> m <= Zlength X ->
 CharArray.full p k (c29_out lo hi k X) **
 CharArray.full (p+k) n (c29_out lo hi n (sublist k m X)) |--
 CharArray.full p (k+n) (c29_out lo hi (k+n) X).
Proof.
 intros.
 pose proof (CharArray.full_merge_to_full p k (k+n)
  (c29_out lo hi k X) (c29_out lo hi n (sublist k m X)) ltac:(lia)) as HH.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in HH.
 rewrite Z.mul_1_r in HH.
 replace (k+n-k) with n in HH by lia.
 rewrite c29_out_append in HH by lia.
 exact HH.
Qed.

Ltac c29_arith :=
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
 rewrite ?Z.mul_1_r, ?Z.quot_1_r in *;
 repeat rewrite unsigned_last_nbits_eq in * by (cbn; lia);
 try lia.
