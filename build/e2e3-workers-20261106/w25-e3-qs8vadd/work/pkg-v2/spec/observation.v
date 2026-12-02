(* Observation relation of the qs8-vadd-minmax equivalence (reviewed together with spec.c).
   Both kernels write batch int8 bytes; the data is integer-only, so the relation is exact equality of the byte lists. *)
From Coq Require Import ZArith List.

Definition outputs_related (x y : list Z) : Prop := x = y.
