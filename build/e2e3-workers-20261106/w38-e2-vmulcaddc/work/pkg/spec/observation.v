(* Observation relation of spec.c::equivalent (f32-vmulcaddc-minmax, x86 SSE 2x vs RVV 2x).

   The two kernels write the same output cells.  A cell that a kernel wrote is related to the same cell of the other kernel when
   the two floats are numerically equal (fp32_eq: +0 and -0 are equal) or both are NaN (the sign and payload of a NaN are not
   observed).  A cell that was not written (the padding of a row, columns >= channels) is `None` on both sides, i.e. it must be
   untouched by both kernels (the output cells outside the written windows are not modified).

   This is the only definition of the observation; everything else in the package is proof infrastructure. *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Import ListNotations.
Local Open Scope Z_scope.

Definition same_value (a b : fp32) : Prop := fp32_eq a b \/ (fp32_isNaN a /\ fp32_isNaN b).

Definition opt_related (a b : option fp32) : Prop :=
  match a, b with
  | None, None => True
  | Some x, Some y => same_value x y
  | _, _ => False
  end.

Definition mem_related (A B : list (option fp32)) : Prop := Forall2 opt_related A B.
