(* Observation authorized by MSG-02c/02f. No exclusion of NaN, Inf or overflow. *)
From Coq Require Import ZArith List.
From VektoRvv Require Import RvvModel.
From SimpleC.SL Require Import FloatLib.
Definition lane_related (a b : Z) : Prop :=
 fp32_eq (of32 a) (of32 b) \/ (isnan32 a = true /\ isnan32 b = true).
Definition outputs_related (xs ys : list Z) : Prop := Forall2 lane_related xs ys.
