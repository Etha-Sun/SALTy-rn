From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.

(* QCP's predicate for an uninitialised local of the vector struct types (`__m256i { unsigned long long s[4]; }`). *)
Definition UndefStructPred__m256i (p : Z) : Assertion :=
  UInt64Array.undef_full &(p # "__m256i" ->ₛ "s") 4.

Definition UndefStructPred__m128i (p : Z) : Assertion :=
  UInt64Array.undef_full &(p # "__m128i" ->ₛ "s") 2.
