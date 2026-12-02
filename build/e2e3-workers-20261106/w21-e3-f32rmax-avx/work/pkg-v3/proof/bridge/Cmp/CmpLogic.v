(* Logic for the f32-rmax comparator: the numeric-or-NaN observation is checked with IEEE equality `x == y` and a
   self-inequality NaN test (x != x holds exactly for NaN).  Also: fp32_eq is symmetric (used by the spec unit). *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Export Mem SeparationLogic.
From VektoSpec Require Export Observation.
From Flocq.IEEE754 Require Import Binary.
Import ListNotations.
Open Scope Z_scope.

Definition bit_same (x y : fp32) : Prop := x = y.
Definition returned_one (r : Z) : Prop := r = 1%Z.

Lemma fp32_eq_sym : forall x y, fp32_eq x y -> fp32_eq y x.
Proof.
  intros x y H. unfold fp32_eq, fp32_compare in *.
  rewrite Binary.Bcompare_swap, H. reflexivity.
Qed.

Lemma outputs_related_of_eq : forall x y, fp32_eq x y -> outputs_related x y.
Proof. intros x y H. left. exact H. Qed.

Lemma nan_self_ne : forall x, fp32_isNaN x -> fp32_ne x x.
Proof.
  intros x H. destruct x; try discriminate H.
  unfold fp32_ne, fp32_compare. simpl. discriminate.
Qed.

Lemma outputs_related_ne_nan : forall x y,
  outputs_related x y -> ~ fp32_eq x y -> fp32_isNaN x /\ fp32_isNaN y.
Proof.
  intros x y [Heq | Hnan] Hne; [contradiction | exact Hnan].
Qed.

Lemma outputs_related_ne_left_self_eq_false : forall x y,
  outputs_related x y -> ~ fp32_eq x y -> fp32_eq x x -> False.
Proof.
  intros x y Hs Hne Heq.
  apply (nan_self_ne x (proj1 (outputs_related_ne_nan x y Hs Hne))). exact Heq.
Qed.

Lemma outputs_related_ne_right_self_eq_false : forall x y,
  outputs_related x y -> ~ fp32_eq x y -> fp32_eq y y -> False.
Proof.
  intros x y Hs Hne Heq.
  apply (nan_self_ne y (proj2 (outputs_related_ne_nan x y Hs Hne))). exact Heq.
Qed.
