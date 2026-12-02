(* Logic for the comparator of the f32-vsigmoid package: the bit-or-NaN observation is checked lane by lane with
   a bits32 primitive and a self-inequality NaN test (x != x holds exactly for NaN). *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Export Mem SeparationLogic.
From VektoSpec Require Export Observation.
From CmpLogic Require Export ListBridge.
Import ListNotations.
Open Scope Z_scope.

Definition bit_same (x y : fp32) : Prop := x = y.
Definition returned_one (r : Z) : Prop := r = 1%Z.

Lemma nan_self_ne : forall x, fp32_isNaN x -> fp32_ne x x.
Proof.
  intros x H. destruct x; try discriminate H.
  unfold fp32_ne, fp32_compare. simpl. discriminate.
Qed.

Lemma same_bits_ne_nan : forall x y,
  same_bits x y -> bits_of_fp32 x <> bits_of_fp32 y -> fp32_isNaN x /\ fp32_isNaN y.
Proof.
  intros x y [Heq | Hnan] Hne; [contradiction | exact Hnan].
Qed.

Lemma same_bits_ne_left_self_eq_false : forall x y,
  same_bits x y -> bits_of_fp32 x <> bits_of_fp32 y -> fp32_eq x x -> False.
Proof.
  intros x y Hs Hne Heq.
  apply (nan_self_ne x (proj1 (same_bits_ne_nan x y Hs Hne))). exact Heq.
Qed.

Lemma same_bits_ne_right_self_eq_false : forall x y,
  same_bits x y -> bits_of_fp32 x <> bits_of_fp32 y -> fp32_eq y y -> False.
Proof.
  intros x y Hs Hne Heq.
  apply (nan_self_ne y (proj2 (same_bits_ne_nan x y Hs Hne))). exact Heq.
Qed.
