(* Observation relation of the f32-ibilinear equivalence (SSE u8 vs RVV u4v) (reviewed together with spec.c).
   same_value: numeric binary32 equality (so +0 = -0), or both operands NaN
   (NaN sign and payload are not observed).
   outputs_related: lane-wise same_value on two output lists. *)
From Coq Require Import List.
From SimpleC.SL Require Import Mem SeparationLogic.

Definition same_value (a b : fp32) : Prop :=
  fp32_eq a b \/ (fp32_isNaN a /\ fp32_isNaN b).

Definition outputs_related := Forall2 same_value.
