(* Observation relation of the s8-rmin equivalence (reviewed together with spec.c).
   The kernels write one s8 value; the relation is exact (integer) equality. *)
From Coq Require Import ZArith.

Definition outputs_related (x y : Z) : Prop := x = y.
