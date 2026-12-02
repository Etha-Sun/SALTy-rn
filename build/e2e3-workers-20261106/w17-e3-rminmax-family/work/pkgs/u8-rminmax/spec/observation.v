(* Observation relation of the u8-rminmax equivalence (reviewed together with spec.c).
   The kernels write two u8 values (min, max); the relation is exact (integer) equality. *)
From Coq Require Import ZArith.

Definition outputs_related (x y : Z) : Prop := x = y.
