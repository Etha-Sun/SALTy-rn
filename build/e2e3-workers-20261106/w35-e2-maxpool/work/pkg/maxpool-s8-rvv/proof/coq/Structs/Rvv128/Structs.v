(* struct predicates of the local registers of the maxpool RVV units (e8, LMUL 2, VLEN 128): one array field s of 32 unsigned bytes *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredvint8m2_t (p : Z) : Assertion :=
  UCharArray.undef_full &(p # "vint8m2_t" ->ₛ "s") 32.
Definition UndefStructPredvuint8m2_t (p : Z) : Assertion :=
  UCharArray.undef_full &(p # "vuint8m2_t" ->ₛ "s") 32.
