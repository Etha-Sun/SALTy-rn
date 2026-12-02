(* MpPtr: exposing / re-merging one cell of the pointer table (the form of the expose / merge Asserts of the units). *)
From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Import ListNotations.
From Mp Require Import MpArr.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma sublist_cons_L : forall (l : list Z) k M, 0 <= k < M -> M <= Zlength l ->
  sublist k M l = Znth k l 0 :: sublist (k + 1) M l.
Proof.
  intros l k M H HM.
  rewrite (sublist_split k M (k + 1) l) by lia.
  rewrite (sublist_single 0 k l) by lia. reflexivity.
Qed.

Lemma ptr_expose : forall x M l k, 0 <= k < M -> Zlength l = M ->
  PtrArray.full x M l |--
    PtrArray.full x k (sublist 0 k l) **
    (x + k * ptr_size_Z) # Ptr |-> Znth k l 0 **
    PtrArray.full (x + k * ptr_size_Z + 1 * ptr_size_Z) (M - k - 1) (sublist (k + 1) M l).
Proof.
  intros x M l k H HL.
  sep_apply (PtrArray.full_split_to_full x k M l (ltac:(lia))).
  rewrite (sublist_cons_L l k M) by lia.
  sep_apply (PtrArray.full_split_to_missing_i (x + k * ptr_size_Z) 0 (M - k) (Znth k l 0 :: sublist (k + 1) M l) 0 (ltac:(lia))).
  sep_apply (PtrArray.missing_i_to_seg_head (x + k * ptr_size_Z) 0 (M - k) (Znth k l 0) (sublist (k + 1) M l)).
  sep_apply (PtrArray.seg_to_full (x + k * ptr_size_Z) (0 + 1) (M - k) (sublist (k + 1) M l)).
  replace (x + k * ptr_size_Z + 0 * ptr_size_Z) with (x + k * ptr_size_Z) by ring.
  replace (x + k * ptr_size_Z + (0 + 1) * ptr_size_Z) with (x + k * ptr_size_Z + 1 * ptr_size_Z) by ring.
  replace (M - k - (0 + 1)) with (M - k - 1) by lia.
  replace (Znth 0 (Znth k l 0 :: sublist (k + 1) M l) 0) with (Znth k l 0) by reflexivity.
  cancel.
Qed.

(* the reverse: put the cell and the two parts back *)
Lemma ptr_merge : forall x M l k, 0 <= k < M -> Zlength l = M ->
    PtrArray.full x k (sublist 0 k l) **
    (x + k * ptr_size_Z) # Ptr |-> Znth k l 0 **
    PtrArray.full (x + k * ptr_size_Z + 1 * ptr_size_Z) (M - k - 1) (sublist (k + 1) M l)
  |-- PtrArray.full x M l.
Proof.
  intros x M l k H HL.
  pose proof (PtrArray.seg_shift (x + k * ptr_size_Z) 1 0 (M - k - 1) (sublist (k + 1) M l)) as [_ SH].
  sep_apply (PtrArray.full_to_seg (x + k * ptr_size_Z + 1 * ptr_size_Z) (M - k - 1) (sublist (k + 1) M l)).
  sep_apply SH.
  pose proof (PtrArray.full_unfold (x + k * ptr_size_Z) (M - k) (sublist (k + 1) M l) (Znth k l 0)) as [_ UF].
  replace (1 + 0) with 1 by lia.
  replace (1 + (M - k - 1)) with (M - k) by lia.
  replace (x + k * ptr_size_Z + 0 * ptr_size_Z) with (x + k * ptr_size_Z) in UF by ring.
  sep_apply UF.
  rewrite <- (sublist_cons_L l k M) by lia.
  pose proof (PtrArray.full_merge_to_full x k M (sublist 0 k l) (sublist k M l) (ltac:(lia))) as MG.
  sep_apply MG.
  rewrite <- (sublist_split 0 M k l) by lia.
  rewrite sublist_self by lia.
  cancel.
Qed.
