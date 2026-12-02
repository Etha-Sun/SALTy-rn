(* spec/observation.v of the maxpool packages: the observation relation of `equivalent` (reviewed part).
   The kernels write channel c of pixel p at byte position p * oinc + c of the output array; two outputs are related when the arrays have the same length and
   agree on every such position.  Bytes outside this rectangle (output stride padding) are not observed. *)
From Coq Require Import ZArith List.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(* the byte positions the kernel writes: channel c of pixel p lives at p * oinc + c *)
Definition mp_written (P C oinc i : Z) : Prop := exists p c, 0 <= p < P /\ 0 <= c < C /\ i = p * oinc + c.

(* observation: the two output arrays have the same length and agree on every written position *)
Definition outputs_related (P C oinc : Z) (A B : list Z) : Prop :=
  Zlength A = Zlength B /\ forall i, mp_written P C oinc i -> Znth i A 0 = Znth i B 0.

