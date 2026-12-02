(* Observation relation of the qs8-vprelu equivalence (reviewed together with spec.c).
   Both kernels write `batch` int8 values; the relation is exact byte-wise equality of the two output buffers. *)
From Coq Require Import ZArith List.

Definition outputs_related (x y : list Z) : Prop := x = y.
