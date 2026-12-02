(* ACLE uint32x2x2_t component-major flat representation. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
Import ListNotations.
Local Open Scope Z_scope.

Lemma tuple_get_cell : forall X k j, 0 <= j < 2 ->
  lane j (n_tuple_get_uint32x2x2_t X k) = lane (2*k+j) X.
Proof. intros. unfold n_tuple_get_uint32x2x2_t, lane at 1. rewrite Znth_ngen by assumption. reflexivity. Qed.
Lemma tuple_set_cell : forall X V k j, 0 <= j < 4 ->
  lane j (n_tuple_set_uint32x2x2_t X V k) =
  if j/2 =? k then lane (j mod 2) V else lane j X.
Proof. intros. unfold n_tuple_set_uint32x2x2_t, lane at 1. rewrite Znth_ngen by assumption. reflexivity. Qed.
Lemma tuple_set_other_component : forall X V k j, 0 <= j < 4 -> j/2 <> k ->
  lane j (n_tuple_set_uint32x2x2_t X V k) = lane j X.
Proof. intros. rewrite tuple_set_cell by assumption. destruct (Z.eqb_spec (j/2) k); [contradiction | reflexivity]. Qed.
Lemma tuple_set_component : forall X V k j, 0 <= k < 2 -> 0 <= j < 2 ->
  lane (2*k+j) (n_tuple_set_uint32x2x2_t X V k) = lane j V.
Proof. intros. assert (k=0 \/ k=1) by lia. assert (j=0 \/ j=1) by lia.
  destruct H1; destruct H2; subst; rewrite tuple_set_cell by lia; reflexivity. Qed.
Lemma tuple_set_mixed_other : forall S V k j, 0 <= j < 4 -> j/2 <> k ->
  Znth j (n_tuple_set_uint32x2x2_t_mixed S V k) None = Znth j S None.
Proof. intros. unfold n_tuple_set_uint32x2x2_t_mixed. rewrite Znth_ngen by assumption.
  destruct (Z.eqb_spec (j/2) k); [contradiction | reflexivity]. Qed.
Lemma tuple_set_length : forall X V k, Zlength (n_tuple_set_uint32x2x2_t X V k) = 4.
Proof. intros. apply Zlength_ngen; lia. Qed.
Lemma tuple_set_mixed_length : forall S V k, Zlength (n_tuple_set_uint32x2x2_t_mixed S V k) = 4.
Proof. intros. apply Zlength_ngen; lia. Qed.
Lemma tuple_flat_get0 : forall a b c d, n_tuple_get_uint32x2x2_t [a;b;c;d] 0 = [a;b].
Proof. reflexivity. Qed.
Lemma tuple_flat_get1 : forall a b c d, n_tuple_get_uint32x2x2_t [a;b;c;d] 1 = [c;d].
Proof. reflexivity. Qed.
Lemma tuple_flat_set0 : forall a b c d u v, n_tuple_set_uint32x2x2_t [a;b;c;d] [u;v] 0 = [u;v;c;d].
Proof. reflexivity. Qed.
Lemma tuple_flat_set1 : forall a b c d u v, n_tuple_set_uint32x2x2_t [a;b;c;d] [u;v] 1 = [a;b;u;v].
Proof. reflexivity. Qed.
Lemma tuple_mixed_flat_set0 : forall a b c d u v,
  n_tuple_set_uint32x2x2_t_mixed [a;b;c;d] [u;v] 0 = [Some u;Some v;c;d].
Proof. reflexivity. Qed.
Lemma tuple_mixed_flat_set1 : forall a b c d u v,
  n_tuple_set_uint32x2x2_t_mixed [a;b;c;d] [u;v] 1 = [a;b;Some u;Some v].
Proof. reflexivity. Qed.
Lemma tuple_two_writes_initialize : forall S A B,
  n_tuple_set_uint32x2x2_t_mixed (n_tuple_set_uint32x2x2_t_mixed S A 0) B 1 =
  some_all [lane 0 A;lane 1 A;lane 0 B;lane 1 B].
Proof. reflexivity. Qed.

Lemma tuple_get_zip0 : forall X Y, n_tuple_get_uint32x2x2_t (n_vzip_u32 X Y) 0 = [lane 0 X;lane 0 Y].
Proof. reflexivity. Qed.
Lemma tuple_get_zip1 : forall X Y, n_tuple_get_uint32x2x2_t (n_vzip_u32 X Y) 1 = [lane 1 X;lane 1 Y].
Proof. reflexivity. Qed.
