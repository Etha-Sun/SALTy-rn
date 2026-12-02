(* Observation relation of the x8-packw x8c8 equivalence (reviewed together with spec.c).
   Outputs are the byte contents of the packed buffers; the kernels are pure integer, so the relation is bytewise equality. *)
From Coq Require Import List ZArith.

Definition outputs_related (l r : list Z) : Prop := l = r.
