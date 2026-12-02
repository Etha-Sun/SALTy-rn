(* Observation relation of the qs8-f32-vcvt NEON <-> AVX2 equivalence (reviewed together with spec.c).
   same_value: the two binary32 results are numerically equal (IEEE ==, so +0.0 = -0.0), or both are NaN
   (NaN sign and payload are not observed).
   outputs_related: lane-wise same_value on two output lists of equal length. *)
From Coq Require Import List ZArith.
From SimpleC.SL Require Import FloatLib.

Definition same_value (a b : fp32) : Prop :=
  fp32_eq a b \/ (fp32_isNaN a /\ fp32_isNaN b).

Definition outputs_related := Forall2 same_value.
