(* Observation relation of the {s8,u8}-vclamp equivalences (reviewed together with spec.c).
   Outputs are byte arrays (lists of element values); the kernels are pure integer, so the relation is
   element-wise equality of the two arrays. *)
From Coq Require Import List ZArith.

Definition outputs_related (x y : list Z) : Prop := x = y.
