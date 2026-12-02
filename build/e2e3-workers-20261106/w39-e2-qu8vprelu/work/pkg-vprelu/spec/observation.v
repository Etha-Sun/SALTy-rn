(* Observation relation of the qu8 prelu equivalences (reviewed together with spec.c).
   Both kernels write `batch` uint8 values; the relation is exact byte-wise equality of the two output buffers. *)
From Coq Require Import ZArith List.

Definition outputs_related (x y : list Z) : Prop := x = y.
