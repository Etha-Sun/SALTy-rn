(* Condition predicates of spec.c (reviewed together with it).
   no_nan_prod sc A : no input lane multiplied by the scale is a NaN (i.e. no NaN input, for a finite non-zero scale). *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Import FloatLib.
From CvtLanes Require Import RvvLanes.

Definition no_nan_prod (sc : fp32) (A : list fp32) : Prop := Forall (fun x => isnan (fp32_mul x sc) = false) A.
