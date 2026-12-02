(* Observation relation of the E2 transposec packages (x8 / x16 / x24 / x64, element size E bytes).
   The visible effect of a transpose kernel is the set of output bytes it writes: output byte k = j*os + r (column j, byte r of
   that output row) is written iff j < block_width and r / E < block_height (the bytes between E*block_height and the output
   stride are padding which a kernel never touches).  Two runs are related iff the buffers have the same size and agree on every
   written byte.  Bytes that are not written keep the caller's initial contents and are not compared (the buffers may start
   with different contents).  Same relation as E3-35 (w26) with the element size as a parameter. *)
From Coq Require Import ZArith List Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE.
Local Open Scope Z_scope.

Definition xt_related (E bw bh os : Z) (R1 R2 : list Z) : Prop :=
  Zlength R1 = Zlength R2 /\
  forall k, 0 <= k < Zlength R1 -> xt_cell E bw bh os k = true -> Znth k R1 0 = Znth k R2 0.

(* the relation as named in spec.c (`outputs_related`): element size, block parameters, then the two final output buffers *)
Definition outputs_related (E bw bh os : Z) (R1 R2 : list Z) : Prop := xt_related E bw bh os R1 R2.
