(* Functional model shared by both x32-unpool kernels (SSE2 and RVV m8).
   Everything here is a definition or a lemma about definitions; nothing is assumed.
   Memory: one backing buffer Y of N 32-bit words (list Z of values in [0, 2^32)); window j starts at word offset Off[j]
   and has `channels` words; the fill phase writes `fill` into every window, the scatter phase writes X[t] at word
   Off[I[t]] + t, for t = 0 .. channels-1, in this order. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* Naming aliases of QCP's UIntArray so that input X, index I and the output buffer are distinct spatial predicates
   (QCP cannot instantiate a With-bound base pointer when several UIntArray::full are in scope). Definitionally UIntArray. *)
Module InUIntArray.
  Definition full (p n : Z) (l : list Z) : Assertion := UIntArray.full p n l.
  Definition missing_i (p i lo hi : Z) (l : list Z) : Assertion := UIntArray.missing_i p i lo hi l.
End InUIntArray.
Module IdxUIntArray.
  Definition full (p n : Z) (l : list Z) : Assertion := UIntArray.full p n l.
  Definition missing_i (p i lo hi : Z) (l : list Z) : Assertion := UIntArray.missing_i p i lo hi l.
End IdxUIntArray.

Definition two64 : Z := 18446744073709551616.
Definition two62 : Z := 4611686018427387904.

(* m copies of the 32-bit word  v mod 2^32  (a 32-bit word is what the cells hold; for an in-range v this is v) *)
Definition rep (v m : Z) : list Z := List.repeat (v mod 4294967296) (Z.to_nat m).

(* the pointer table: entry j = base + 4 * Off[j] *)
Definition unpool_tab (y : Z) (Off : list Z) : list Z := map (fun o => y + 4 * o) Off.

Definition unpool_win_ok (Off : list Z) (c N : Z) : Prop :=
  forall j, 0 <= j < Zlength Off -> 0 <= Znth j Off 0 /\ Znth j Off 0 + c <= N.
Definition unpool_idx_ok (I : list Z) (k : Z) : Prop :=
  forall t, 0 <= t < Zlength I -> 0 <= Znth t I 0 /\ Znth t I 0 < k.

(* cells [a, a + m) := v *)
Definition set_range (S : list Z) (a m v : Z) : list Z :=
  sublist 0 a S ++ rep v m ++ sublist (a + m) (Zlength S) S.

(* fill phase after the windows Offs have been processed in order *)
Fixpoint fills (S : list Z) (Offs : list Z) (c v : Z) : list Z :=
  match Offs with
  | nil => S
  | o :: r => fills (set_range S o c v) r c v
  end.

(* scatter phase: the first n steps *)
Definition scat_step (Off X I : list Z) (S : list Z) (t : Z) : list Z :=
  replace_Znth (Znth (Znth t I 0) Off 0 + t) (Znth t X 0) S.
Fixpoint scat_n (Off X I : list Z) (S : list Z) (n : nat) : list Z :=
  match n with
  | O => S
  | Datatypes.S k => scat_step Off X I (scat_n Off X I S k) (Z.of_nat k)
  end.

Definition scat (Off X I S : list Z) (n : Z) : list Z := scat_n Off X I S (Z.to_nat n).

Definition unpool_ref (Off X I : list Z) (fill c : Z) (Out : list Z) : list Z :=
  scat Off X I (fills Out Off c fill) c.

(* ---------------------------------------------------------------- lemmas *)

Lemma Zlength_rep : forall v m, 0 <= m -> Zlength (rep v m) = m.
Proof. intros. unfold rep. rewrite Zlength_correct, repeat_length. lia. Qed.

Lemma Zlength_set_range : forall S a m v, 0 <= a -> 0 <= m -> a + m <= Zlength S -> Zlength (set_range S a m v) = Zlength S.
Proof.
  intros. unfold set_range. rewrite !Zlength_app, Zlength_rep, !Zlength_sublist by lia. lia.
Qed.

Lemma Zlength_fills : forall Offs S c v, 0 <= c -> (forall o, In o Offs -> 0 <= o /\ o + c <= Zlength S) ->
  Zlength (fills S Offs c v) = Zlength S.
Proof.
  induction Offs as [|o r IH]; intros S c v Hc H; simpl; [reflexivity|].
  assert (Ho : 0 <= o /\ o + c <= Zlength S) by (apply H; left; reflexivity).
  rewrite IH.
  - apply Zlength_set_range; lia.
  - assumption.
  - intros o' Ho'. rewrite Zlength_set_range by lia. apply H. right; assumption.
Qed.

Lemma fills_app : forall A B S c v, fills S (A ++ B) c v = fills (fills S A c v) B c v.
Proof. induction A as [|o r IH]; intros; simpl; [reflexivity | apply IH]. Qed.
