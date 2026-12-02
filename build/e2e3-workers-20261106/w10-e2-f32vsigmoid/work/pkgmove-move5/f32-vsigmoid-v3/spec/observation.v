(* Observation relation of the f32-vsigmoid equivalence (reviewed together with spec.c).
   same_bits: the two binary32 results have the same bit pattern, or both are NaN (NaN sign and payload not
   observed).  This is STRICTER than numeric equality: +0.0 and -0.0 are different observations.
   outputs_related: lane-wise same_bits on two output lists of equal length. *)
From Coq Require Import List ZArith.
From SimpleC.SL Require Import FloatLib.

Definition same_bits (a b : fp32) : Prop :=
  bits_of_fp32 a = bits_of_fp32 b \/ (fp32_isNaN a /\ fp32_isNaN b).

Definition outputs_related := Forall2 same_bits.

Lemma same_bits_refl : forall a, same_bits a a.
Proof. intros a. left. reflexivity. Qed.

Lemma same_bits_of_eq : forall a b, a = b -> same_bits a b.
Proof. intros a b H. subst. apply same_bits_refl. Qed.
