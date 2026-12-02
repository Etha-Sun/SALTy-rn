From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredvfloat32m4_t (p:Z) : Assertion := UIntArray.undef_full &(p # "vfloat32m4_t" ->ₛ "s") 32.
