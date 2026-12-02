(* Observation relation of the u8-rmax equivalence (reviewed together with spec.c).
   The kernels write one u8 value; the relation is exact (integer) equality. *)
From Coq Require Import ZArith.

Definition outputs_related (x y : Z) : Prop := x = y.
