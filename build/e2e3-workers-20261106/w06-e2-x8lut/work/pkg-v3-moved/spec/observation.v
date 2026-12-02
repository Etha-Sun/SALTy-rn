(* Observation relation of the x8-lut equivalence (reviewed together with spec.c).
   Outputs are byte lists; the kernels are pure integer, so the relation is bytewise equality. *)
From Coq Require Import List ZArith.

Definition outputs_related (l r : list Z) : Prop := l = r.
