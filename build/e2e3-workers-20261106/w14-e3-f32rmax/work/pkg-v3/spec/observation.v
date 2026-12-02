(* Observation relation and checked-VLEN set of the f32-rmax equivalence (reviewed together with spec.c).
   same_bits: the two binary32 results have the same bit pattern, or both are NaN (NaN sign and payload are not
   observed).  This is STRICTER than numeric equality: +0.0 and -0.0 are different observations.
   outputs_related: the observation on the two output cells (one float each).
   vmax_checked: the possible VLMAX of the RVV kernel's LMUL=8 / SEW=32 vtype for the VLENs that the package proves
   (VLEN 128, 256, 512 give 32, 64, 128 lanes); spec.c quantifies over exactly these. *)
From Coq Require Import List ZArith.
From SimpleC.SL Require Import FloatLib.

Definition same_bits (a b : fp32) : Prop :=
  bits_of_fp32 a = bits_of_fp32 b \/ (fp32_isNaN a /\ fp32_isNaN b).

Definition outputs_related (a b : fp32) : Prop := same_bits a b.

Definition vmax_checked (v : Z) : Prop := v = 32%Z \/ v = 64%Z \/ v = 128%Z.

Lemma same_bits_refl : forall a, same_bits a a.
Proof. intros a. left. reflexivity. Qed.

Lemma same_bits_of_eq : forall a b, a = b -> same_bits a b.
Proof. intros a b H. subst. apply same_bits_refl. Qed.
