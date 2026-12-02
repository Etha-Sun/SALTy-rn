(* Exact one-array struct layouts from the pinned RVV header. *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredvfloat32m1_t (p:Z):Assertion := UIntArray.undef_full &(p # "vfloat32m1_t" ->ₛ "s") 16.
Definition UndefStructPredvfloat32m1x6_t (p:Z):Assertion := UIntArray.undef_full &(p # "vfloat32m1x6_t" ->ₛ "s") 96.
Definition UndefStructPredvint32m1_t (p:Z):Assertion := UIntArray.undef_full &(p # "vint32m1_t" ->ₛ "s") 16.
Definition UndefStructPredvuint32m1_t (p:Z):Assertion := UIntArray.undef_full &(p # "vuint32m1_t" ->ₛ "s") 16.
Definition UndefStructPredvbool32_t (p:Z):Assertion := UCharArray.undef_full &(p # "vbool32_t" ->ₛ "s") 16.
