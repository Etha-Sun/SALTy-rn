(* Struct predicates of the local x86 register variables of the SSE2 units (struct __m128i { unsigned int s[4]; }). *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Strings.String.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Import Snaive_C_Rules64.
Local Open Scope sac.

Definition UndefStructPred__m128i (p : Z) : Assertion := UIntArray.undef_full &(p # "__m128i" ->ₛ "s") 4.
