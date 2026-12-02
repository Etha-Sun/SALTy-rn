(* VektoRvv.RvvArray -- supervisor ruling 10: the store contracts consume undef_full(p, vl); the lemma full |-- undef_full lets callers
   whose output buffer holds an initialised value ("overwrite", W07/W08 style) use them.  These are QCP's own lemmas, restated per
   array module used by the library so that the dependency is explicit and checked. *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma full_to_undef_char : forall x n l, CharArray.full x n l |-- CharArray.undef_full x n.
Proof. intros. apply CharArray.full_to_undef_full. Qed.
Lemma full_to_undef_uchar : forall x n l, UCharArray.full x n l |-- UCharArray.undef_full x n.
Proof. intros. apply UCharArray.full_to_undef_full. Qed.
Lemma full_to_undef_ushort : forall x n l, UShortArray.full x n l |-- UShortArray.undef_full x n.
Proof. intros. apply UShortArray.full_to_undef_full. Qed.
Lemma full_to_undef_uint : forall x n l, UIntArray.full x n l |-- UIntArray.undef_full x n.
Proof. intros. apply UIntArray.full_to_undef_full. Qed.
Lemma full_to_undef_float : forall x n l, FloatArray.full x n l |-- FloatArray.undef_full x n.
Proof. intros. apply FloatArray.full_to_undef_full. Qed.

From Coq Require Import Lia.

(* v1.6.6: only active destination cells are owned. Every gap, inactive cell,
   and external resource is outside these assertions and is preserved by frame. *)
Import ListNotations.
Local Open Scope Z_scope.
Fixpoint rv_sparse_undef_nat (p s : Z) (n : nat) : Assertion :=
  match n with
  | O => emp
  | S k => (p # UInt |->_) ** rv_sparse_undef_nat (p+s) s k
  end.
Fixpoint rv_sparse_full_nat (p s : Z) (n : nat) (A : list Z) : Assertion :=
  match n with
  | O => emp
  | S k => (p # UInt |-> (hd 0 A)) ** rv_sparse_full_nat (p+s) s k (tl A)
  end.
Definition rv_sparse_undef (p s vl : Z) : Assertion :=
  rv_sparse_undef_nat p s (Z.to_nat vl).
Definition rv_sparse_full (p s vl : Z) (A : list Z) : Assertion :=
  rv_sparse_full_nat p s (Z.to_nat vl) A.
Lemma rv_sparse_undef_zero : forall p s, rv_sparse_undef p s 0 = emp.
Proof. reflexivity. Qed.
Lemma rv_sparse_full_zero : forall p s A, rv_sparse_full p s 0 A = emp.
Proof. reflexivity. Qed.
Lemma rv_sparse_undef_cons : forall p s vl, 0 <= vl ->
  rv_sparse_undef p s (vl+1) = (p # UInt |->_) ** rv_sparse_undef (p+s) s vl.
Proof. intros. unfold rv_sparse_undef. rewrite Z2Nat.inj_add by lia. simpl.
  rewrite Nat.add_1_r. reflexivity. Qed.
Lemma rv_sparse_full_cons : forall p s vl A, 0 <= vl ->
  rv_sparse_full p s (vl+1) A =
    (p # UInt |-> (hd 0 A)) ** rv_sparse_full (p+s) s vl (tl A).
Proof. intros. unfold rv_sparse_full. rewrite Z2Nat.inj_add by lia. simpl.
  rewrite Nat.add_1_r. reflexivity. Qed.
Lemma rv_sparse_full_to_undef_nat : forall n p s A,
  rv_sparse_full_nat p s n A |-- rv_sparse_undef_nat p s n.
Proof.
  induction n; intros; simpl; [entailer!|].
  apply derivable1_sepcon_mono; [apply store_uint_undef_store_uint|apply IHn].
Qed.
Lemma rv_sparse_full_to_undef : forall p s vl A,
  rv_sparse_full p s vl A |-- rv_sparse_undef p s vl.
Proof. intros. apply rv_sparse_full_to_undef_nat. Qed.
Lemma rv_sparse_frame : forall p s vl A (F : Assertion),
  rv_sparse_full p s vl A ** F |-- rv_sparse_undef p s vl ** F.
Proof. intros. apply derivable1_sepcon_mono;
  [apply rv_sparse_full_to_undef|entailer!]. Qed.
Lemma rv_sparse_full_nat_prefix : forall n p s A,
  rv_sparse_full_nat p s n (firstn n A) = rv_sparse_full_nat p s n A.
Proof.
  induction n; intros; [reflexivity|].
  destruct A; cbn [firstn rv_sparse_full_nat hd tl]; [reflexivity|].
  rewrite IHn; reflexivity.
Qed.
Lemma rv_sparse_two_with_gap : forall p a b (F : Assertion),
  rv_sparse_full p 8 2 [a;b] ** F --||--
  ((p # UInt |-> a) ** ((p+8) # UInt |-> b) ** emp) ** F.
Proof. intros. unfold rv_sparse_full; simpl; split; entailer!. Qed.
