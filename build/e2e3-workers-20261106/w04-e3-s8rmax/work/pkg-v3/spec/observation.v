(* Observation relation of the s8-rmax equivalence (reviewed together with spec.c).
   The kernels return one int8 value; the relation is exact equality. *)
From Coq Require Import ZArith.

Definition outputs_related (x y : Z) : Prop := x = y.
