(* Observation relation of the f32-qs8-vcvt equivalence (reviewed together with spec.c).
   Both kernels write batch/4 int8 values; the relation is exact element-wise equality of the two output buffers. *)
From Coq Require Import ZArith List.

Definition outputs_related (x y : list Z) : Prop := x = y.
