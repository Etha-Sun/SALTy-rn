From Coq Require Import ZArith Strings.String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPreduint32x2_t(p:Z):Assertion := UIntArray.undef_full (&(p # "uint32x2_t" ->ₛ "s")) 2.

Definition UndefStructPreduint32x2x2_t(p:Z):Assertion := UIntArray.undef_full (&(p # "uint32x2x2_t" ->ₛ "s")) 4.
