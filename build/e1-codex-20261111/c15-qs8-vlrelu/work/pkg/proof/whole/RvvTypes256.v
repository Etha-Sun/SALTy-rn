From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope sac.
Definition UndefStructPredvint16m8_t(p:Z):Assertion := UShortArray.undef_full &(p # "vint16m8_t" ->ₛ "s") 128.
Definition UndefStructPredvint8m4_t(p:Z):Assertion := UCharArray.undef_full &(p # "vint8m4_t" ->ₛ "s") 128.
Definition UndefStructPredvbool2_t(p:Z):Assertion := UCharArray.undef_full &(p # "vbool2_t" ->ₛ "s") 128.
