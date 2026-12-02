(* Views and spatial bridges for the actual shared mixed_full contract.
   No intrinsic contracts or extra initialization assumptions. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition gap_state (X Y : list fp32) (u : Z) : list (option fp32) :=
  ((some_all X ++ [None]) ++ some_all Y) ++ repeat None (Z.to_nat u).
Definition gap_cells (p : Z) (X Y : list fp32) (u : Z) : Assertion :=
  FloatArray.full p 1 X ** FloatArray.undef_full (p+4) 1 **
  FloatArray.full (p+8) 1 Y ** FloatArray.undef_full (p+12) u.

Lemma gap_assemble : forall p X Y u, 0 <= u ->
  gap_cells p X Y u |-- FloatArray.mixed_full p (3+u) (gap_state X Y u).
Proof.
  intros p X Y u Hu. unfold gap_cells, gap_state, some_all.
  sep_apply (FloatArray.full_to_mixed_full p 1 X).
  sep_apply (FloatArray.undef_full_to_mixed_full (p+4) 1).
  sep_apply (FloatArray.full_to_mixed_full (p+8) 1 Y).
  sep_apply (FloatArray.undef_full_to_mixed_full (p+12) u).
  change (repeat (@None fp32) (Z.to_nat 1)) with [@None fp32].
  pose proof (FloatArray.mixed_full_merge_to_mixed_full p 1 2
    (map (@Some fp32) X) [None] ltac:(lia)) as H1.
  unfold StoreFloatAsElement.sizeA in H1. change (sizeof(FLOAT)) with 4 in H1. replace (p+1*4) with (p+4) in H1 by lia. replace (2-1) with 1 in H1 by lia. sep_apply H1.
  pose proof (FloatArray.mixed_full_merge_to_mixed_full p 2 3
    (map (@Some fp32) X ++ [None]) (map (@Some fp32) Y) ltac:(lia)) as H2.
  unfold StoreFloatAsElement.sizeA in H2. change (sizeof(FLOAT)) with 4 in H2. replace (p+2*4) with (p+8) in H2 by lia. replace (3-2) with 1 in H2 by lia. sep_apply H2.
  pose proof (FloatArray.mixed_full_merge_to_mixed_full p 3 (3+u)
    ((map (@Some fp32) X ++ [None]) ++ map (@Some fp32) Y)
    (repeat None (Z.to_nat u)) ltac:(lia)) as H3.
  unfold StoreFloatAsElement.sizeA in H3. change (sizeof(FLOAT)) with 4 in H3. replace (p+3*4) with (p+12) in H3 by lia.
  replace (3+u-3) with u in H3 by lia. sep_apply H3. entailer!.
Qed.

Lemma length_one : forall {A} (X : list A), Zlength X = 1 -> exists x, X = [x].
Proof.
  intros A X HX. destruct X as [|x xs].
  - rewrite Zlength_nil in HX. lia.
  - destruct xs as [|y ys].
    + exists x. reflexivity.
    + pose proof (Zlength_nonneg ys). rewrite !Zlength_cons in HX. lia.
Qed.

Lemma gap_restore : forall p X Y u,
  Zlength X = 1 -> Zlength Y = 1 -> 0 <= u ->
  FloatArray.mixed_full p (3+u) (gap_state X Y u) |-- gap_cells p X Y u.
Proof.
  intros p X Y u HX HY Hu.
  destruct (length_one X HX) as [x ->]. destruct (length_one Y HY) as [y ->].
  assert (HS : sublist 0 3 (gap_state [x] [y] u) = [Some x; None; Some y]).
  { unfold gap_state, some_all, sublist. simpl. reflexivity. }
  assert (HT : sublist 3 (3+u) (gap_state [x] [y] u) = repeat None (Z.to_nat u)).
  { change (sublist 3 (3+u) ([Some x; None; Some y] ++ repeat None (Z.to_nat u)) = repeat (@None fp32) (Z.to_nat u)).
    assert (HA : Zlength [Some x; None; Some y] = 3) by reflexivity.
    assert (HB : Zlength (repeat (@None fp32) (Z.to_nat u)) = u) by (rewrite Zlength_correct, repeat_length; lia).
    rewrite (sublist_split_app_r 3 (3+u) 3) by lia.
    replace (3-3) with 0 by lia. replace (3+u-3) with u by lia.
    apply sublist_self. rewrite Zlength_correct, repeat_length. lia. }
  pose proof (FloatArray.mixed_full_split_to_mixed_full p 3 (3+u) (gap_state [x] [y] u) ltac:(lia)) as H1.
  rewrite HS, HT in H1. unfold StoreFloatAsElement.sizeA in H1. change (sizeof(FLOAT)) with 4 in H1. replace (p+3*4) with (p+12) in H1 by lia.
  replace (3+u-3) with u in H1 by lia. sep_apply H1.
  pose proof (FloatArray.mixed_full_split_to_mixed_full p 2 3 [Some x;None;Some y] ltac:(lia)) as H2.
  unfold StoreFloatAsElement.sizeA in H2. change (sizeof(FLOAT)) with 4 in H2. replace (p+2*4) with (p+8) in H2 by lia. cbn [sublist] in H2. sep_apply H2.
  pose proof (FloatArray.mixed_full_split_to_mixed_full p 1 2 [Some x;None] ltac:(lia)) as H3.
  unfold StoreFloatAsElement.sizeA in H3. change (sizeof(FLOAT)) with 4 in H3. replace (p+1*4) with (p+4) in H3 by lia. cbn [sublist] in H3. sep_apply H3.
  sep_apply (FloatArray.mixed_full_to_full p 1 [x]).
  sep_apply (FloatArray.mixed_full_to_undef_full (p+4) 1 [None]).
  sep_apply (FloatArray.mixed_full_to_full (p+8) 1 [y]).
  sep_apply (FloatArray.mixed_full_to_undef_full (p+12) u (repeat None (Z.to_nat u))).
  unfold gap_cells. entailer!.
Qed.

Lemma float_prefix_join4 : forall p X,
 FloatArray.full p 1 X ** FloatArray.undef_full (p+4) 3 |--
 FloatArray.mixed_full p 4 (some_pre X 3).
Proof.
 intros p X. prop_apply FloatArray.full_Zlength. Intros.
 destruct (length_one X H) as [x ->].
 unfold some_pre. cbn [app map Z.to_nat repeat].
 unfold FloatArray.mixed_full, FloatArray.full, FloatArray.undef_full, store_array, store_undef_array.
 simpl. unfold FloatArray.mixedstoreA, StoreFloatAsElement.storeA, StoreFloatAsElement.undefstoreA.
 csimpl. replace (p+4+0) with (p+4) by lia.
 replace (p+4+4) with (p+8) by lia. replace (p+4+8) with (p+12) by lia. entailer!.
Qed.
Lemma float_prefix_restore4 : forall p X,
 FloatArray.mixed_full p 4 (some_pre X 3) |--
 FloatArray.full p 1 X ** FloatArray.undef_full (p+4) 3.
Proof.
 intros p X. prop_apply FloatArray.mixed_full_Zlength. Intros.
 rewrite Zlength_some_pre in H by lia.
 assert (HX : Zlength X = 1) by lia. destruct (length_one X HX) as [x ->].
 unfold some_pre. cbn [app map Z.to_nat repeat].
 unfold FloatArray.mixed_full, FloatArray.full, FloatArray.undef_full, store_array, store_undef_array.
 simpl. unfold FloatArray.mixedstoreA, StoreFloatAsElement.storeA, StoreFloatAsElement.undefstoreA.
 csimpl. replace (p+4+0) with (p+4) by lia.
 replace (p+4+4) with (p+8) by lia. replace (p+4+8) with (p+12) by lia. entailer!.
Qed.
Lemma uint_prefix_join4 : forall p X,
 UIntArray.full p 1 X ** UIntArray.undef_full (p+4) 3 |--
 UIntArray.mixed_full p 4 (some_pre X 3).
Proof.
 intros p X. prop_apply UIntArray.full_Zlength. Intros.
 destruct (length_one X H) as [x ->].
 unfold some_pre. cbn [app map Z.to_nat repeat].
 unfold UIntArray.mixed_full, UIntArray.full, UIntArray.undef_full, store_array, store_undef_array.
 simpl. unfold UIntArray.mixedstoreA, StoreUIntAsElement.storeA, StoreUIntAsElement.undefstoreA.
 csimpl. replace (p+4+0) with (p+4) by lia.
 replace (p+4+4) with (p+8) by lia. replace (p+4+8) with (p+12) by lia. entailer!.
Qed.
Lemma uint_prefix_restore4 : forall p X,
 UIntArray.mixed_full p 4 (some_pre X 3) |--
 UIntArray.full p 1 X ** UIntArray.undef_full (p+4) 3.
Proof.
 intros p X. prop_apply UIntArray.mixed_full_Zlength. Intros.
 rewrite Zlength_some_pre in H by lia.
 assert (HX : Zlength X = 1) by lia. destruct (length_one X HX) as [x ->].
 unfold some_pre. cbn [app map Z.to_nat repeat].
 unfold UIntArray.mixed_full, UIntArray.full, UIntArray.undef_full, store_array, store_undef_array.
 simpl. unfold UIntArray.mixedstoreA, StoreUIntAsElement.storeA, StoreUIntAsElement.undefstoreA.
 csimpl. replace (p+4+0) with (p+4) by lia.
 replace (p+4+4) with (p+8) by lia. replace (p+4+8) with (p+12) by lia. entailer!.
Qed.
