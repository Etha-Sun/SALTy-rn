(* Facts that follow from the array predicates of the QCP separation-logic library (adapted from the w26 package, XtMem):
   a UCharArray::full holds only byte values and its list has exactly the stated length. Derived, not assumed. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import XtLib.XtBaseE XtLib.XtDefs.
Local Open Scope sac.

Lemma xt_full_length : forall x n l, UCharArray.full x n l |-- “ Zlength l = n ”.
Proof. intros. apply UCharArray.full_Zlength. Qed.

Lemma xt_rec_bytes : forall l x lo hi,
  store_array_rec StoreUCharAsElement.storeA x lo hi l |-- “ xt_bytesb l = true ”.
Proof.
  induction l; intros; simpl store_array_rec.
  - entailer!.
  - unfold StoreUCharAsElement.storeA.
    prop_apply valid_store_uchar.
    prop_apply (IHl x (lo + 1) hi).
    entailer!.
    simpl.
    destruct H as [[Ha Hb] _].
    unfold Byte.max_unsigned in Hb. simpl in Hb.
    rewrite H0.
    assert (E1 : Z.leb 0 a = true) by (apply Z.leb_le; lia).
    assert (E2 : Z.ltb a 256 = true) by (apply Z.ltb_lt; lia).
    rewrite E1, E2. reflexivity.
Qed.

Lemma xt_full_bytes : forall x n l, UCharArray.full x n l |-- “ xt_bytes l = 1 ”.
Proof.
  intros. unfold UCharArray.full, store_array.
  prop_apply (xt_rec_bytes l x 0 n).
  entailer!.
  unfold xt_bytes. rewrite H. reflexivity.
Qed.

