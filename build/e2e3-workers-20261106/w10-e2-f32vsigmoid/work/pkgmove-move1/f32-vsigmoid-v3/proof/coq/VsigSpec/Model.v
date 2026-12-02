(* Model of the spec unit: the undefined-struct predicate of the one-byte parameter struct xnn_f32_default_params. *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredxnn_f32_default_params (p : Z) : Assertion :=
  &(p # "xnn_f32_default_params" ->ₛ "unused") # Char |->_ .
