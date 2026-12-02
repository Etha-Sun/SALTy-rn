(* struct predicate of the local register vfill (SSE2 __m128i): a struct with one array field s of 4 unsigned lanes *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPred__m128i (p : Z) : Assertion :=
  UIntArray.undef_full &(p # "__m128i" ->ₛ "s") 4.
