(* Model of the RmaxAvx units: undefined-struct predicates of the x86 vector register types
   (a register is a struct with one unsigned-int array field "s": 8 lanes for __m256/__m256i, 4 for __m128/__m128i). *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPred__m256 (p : Z) : Assertion :=
  UIntArray.undef_full &(p # "__m256" ->ₛ "s") 8.
Definition UndefStructPred__m256i (p : Z) : Assertion :=
  UIntArray.undef_full &(p # "__m256i" ->ₛ "s") 8.
Definition UndefStructPred__m128 (p : Z) : Assertion :=
  UIntArray.undef_full &(p # "__m128" ->ₛ "s") 4.
Definition UndefStructPred__m128i (p : Z) : Assertion :=
  UIntArray.undef_full &(p # "__m128i" ->ₛ "s") 4.
Definition UndefStructPred__m64 (p : Z) : Assertion :=
  UIntArray.undef_full &(p # "__m64" ->ₛ "s") 2.
