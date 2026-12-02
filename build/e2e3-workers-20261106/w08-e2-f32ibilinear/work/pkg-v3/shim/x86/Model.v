(* Model of the SSE units: undefined-struct predicate of the register types (a register is a struct with one
   unsigned-int array field "s": 4 lanes for __m128, 2 for __m64), and the splat helper of the loop invariants. *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope sac.
Definition UndefStructPred__m128 (p : Z) : Assertion :=
  UIntArray.undef_full &(p # "__m128" ->ₛ "s") 4.
Definition UndefStructPred__m64 (p : Z) : Assertion :=
  UIntArray.undef_full &(p # "__m64" ->ₛ "s") 2.
Definition sse_splat (z : Z) : list Z := [z; z; z; z].
