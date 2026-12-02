From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.

(* QCP's predicate for an uninitialised local of the HVX struct types (`HVX_Vector { unsigned char s[128]; }`, pair: 256). *)
Definition UndefStructPredHVX_Vector (p : Z) : Assertion :=
  UCharArray.undef_full &(p # "HVX_Vector" ->ₛ "s") 128.

Definition UndefStructPredHVX_VectorPair (p : Z) : Assertion :=
  UCharArray.undef_full &(p # "HVX_VectorPair" ->ₛ "s") 256.
