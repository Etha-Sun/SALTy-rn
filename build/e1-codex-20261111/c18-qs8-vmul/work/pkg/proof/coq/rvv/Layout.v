From Coq Require Import ZArith String.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
(* Actual C struct layout: exactly one unsigned cell array; not an intrinsic contract. *)
Definition UndefStructPredvint8m2_t (p:Z) : Assertion :=
 UCharArray.undef_full &(p # "vint8m2_t" ->ₛ "s") 32.
Definition UndefStructPredvint16m4_t (p:Z) : Assertion :=
 UShortArray.undef_full &(p # "vint16m4_t" ->ₛ "s") 32.
Definition UndefStructPredvint32m8_t (p:Z) : Assertion :=
 UIntArray.undef_full &(p # "vint32m8_t" ->ₛ "s") 32.
Definition UndefStructPredvfloat32m8_t (p:Z) : Assertion :=
 UIntArray.undef_full &(p # "vfloat32m8_t" ->ₛ "s") 32.
