From Coq Require Import ZArith String.
From XtRvv Require Export RvvState.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPredvuint32m2_t (p:Z) : Assertion := UIntArray.undef_full &(p # "vuint32m2_t" ->ₛ "s") 8.
Definition UndefStructPredvuint32m2x2_t (p:Z) : Assertion := UIntArray.undef_full &(p # "vuint32m2x2_t" ->ₛ "s") 16.
Definition UndefStructPredvuint32m2x3_t (p:Z) : Assertion := UIntArray.undef_full &(p # "vuint32m2x3_t" ->ₛ "s") 24.
Definition UndefStructPredvuint32m2x4_t (p:Z) : Assertion := UIntArray.undef_full &(p # "vuint32m2x4_t" ->ₛ "s") 32.
