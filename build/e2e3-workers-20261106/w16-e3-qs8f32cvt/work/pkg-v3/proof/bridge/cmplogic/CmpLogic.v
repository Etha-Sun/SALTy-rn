(* Logic for the comparator of the qs8-f32-vcvt package: the numeric-or-NaN observation is checked lane by lane with
   IEEE == and a self-inequality NaN test (x != x holds exactly for NaN). *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Export Mem SeparationLogic.
From VektoSpec Require Export Observation.
From CmpLogic Require Export ListBridge.
Import ListNotations.
Open Scope Z_scope.

Definition kept_same (x y : fp32) : Prop := x = y.
Definition returned_one (r : Z) : Prop := r = 1%Z.

Lemma nan_self_ne : forall x, fp32_isNaN x -> fp32_ne x x.
Proof.
  intros x H. destruct x; try discriminate H.
  unfold fp32_ne, fp32_compare. simpl. discriminate.
Qed.

Lemma same_value_ne_nan : forall x y,
  same_value x y -> fp32_ne x y -> fp32_isNaN x /\ fp32_isNaN y.
Proof.
  intros x y [Heq | Hnan] Hne; [exfalso; exact (Hne Heq) | exact Hnan].
Qed.

Lemma same_value_ne_left_self_eq_false : forall x y,
  same_value x y -> fp32_ne x y -> fp32_eq x x -> False.
Proof.
  intros x y Hs Hne Heq.
  apply (nan_self_ne x (proj1 (same_value_ne_nan x y Hs Hne))). exact Heq.
Qed.

Lemma same_value_ne_right_self_eq_false : forall x y,
  same_value x y -> fp32_ne x y -> fp32_eq y y -> False.
Proof.
  intros x y Hs Hne Heq.
  apply (nan_self_ne y (proj2 (same_value_ne_nan x y Hs Hne))). exact Heq.
Qed.
