(* QCP local-object layout predicates, following W22; no intrinsic semantics. *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredfloat32x4_t (p : Z) : Assertion := UIntArray.undef_full &(p # "float32x4_t" ->ₛ "s") 4.
Definition UndefStructPredfloat32x2_t (p : Z) : Assertion := UIntArray.undef_full &(p # "float32x2_t" ->ₛ "s") 2.
Definition UndefStructPreduint32x4_t (p : Z) : Assertion := UIntArray.undef_full &(p # "uint32x4_t" ->ₛ "s") 4.
Definition UndefStructPreduint32x2_t (p : Z) : Assertion := UIntArray.undef_full &(p # "uint32x2_t" ->ₛ "s") 2.
