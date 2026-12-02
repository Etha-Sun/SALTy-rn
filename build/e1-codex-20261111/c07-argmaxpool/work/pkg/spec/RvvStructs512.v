From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope sac.
Definition UndefStructPredvfloat32m8_t (p:Z) : Assertion := UIntArray.undef_full &(p # "vfloat32m8_t" ->ₛ "s") 128.
Definition UndefStructPredvuint32m8_t (p:Z) : Assertion := UIntArray.undef_full &(p # "vuint32m8_t" ->ₛ "s") 128.
Definition UndefStructPredvbool4_t (p:Z) : Assertion := UCharArray.undef_full &(p # "vbool4_t" ->ₛ "s") 128.
