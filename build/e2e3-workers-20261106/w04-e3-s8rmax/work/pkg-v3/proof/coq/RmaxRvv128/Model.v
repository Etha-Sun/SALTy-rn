(* Per-VLEN model for the RmaxRvv128 units: undefined-struct predicates for the vector register types
   (a vector register is a struct with one int8 array field "s"; m8 has 128 lanes, m1 has 16). *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredvint8m8_t (p : Z) : Assertion :=
  CharArray.undef_full &(p # "vint8m8_t" ->ₛ "s") 128.
Definition UndefStructPredvint8m1_t (p : Z) : Assertion :=
  CharArray.undef_full &(p # "vint8m1_t" ->ₛ "s") 16.
