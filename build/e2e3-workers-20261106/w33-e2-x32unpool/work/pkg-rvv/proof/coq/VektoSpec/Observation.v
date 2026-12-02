(* Observation relation of the x32-unpool equivalence (SSE2 vs RVV m8) (reviewed together with spec.c).
   The data are 32-bit integers (no floating point, no NaN): outputs_related is plain equality of the two
   output buffers Y (whole buffer, including cells outside every window). *)
From Coq Require Import List ZArith.

Definition outputs_related (a b : list Z) : Prop := a = b.
