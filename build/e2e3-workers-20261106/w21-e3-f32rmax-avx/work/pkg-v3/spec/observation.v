(* Observation relation of the f32-rmax equivalence (reviewed together with spec.c).
   fp32_related a b: the two binary32 results are numerically equal (IEEE equality, so +0.0 and -0.0 are equal),
   or both are NaN (NaN sign and payload are not observed).
   outputs_related: the observation on the two output cells (one float each). *)
From Coq Require Import List ZArith.
From SimpleC.SL Require Import FloatLib.

Definition fp32_related (a b : fp32) : Prop := fp32_eq a b \/ (fp32_isNaN a /\ fp32_isNaN b).

Definition outputs_related (a b : fp32) : Prop := fp32_related a b.
