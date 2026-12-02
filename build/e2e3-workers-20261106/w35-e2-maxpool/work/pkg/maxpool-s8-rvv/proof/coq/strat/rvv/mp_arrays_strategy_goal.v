Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Definition mp_arrays_strategy1 :=
  forall (p : Z) (l : (@list Z)) (n : Z),
    TT &&
    emp **
    ((CharArray.full p n l))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((CharArray.undef_full p n))
    ).

Definition mp_arrays_strategy2 :=
  forall (p : Z) (l : (@list Z)) (n : Z),
    TT &&
    emp **
    ((UCharArray.full p n l))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((UCharArray.undef_full p n))
    ).

Module Type mp_arrays_Strategy_Correct.

  Axiom mp_arrays_strategy1_correctness : mp_arrays_strategy1.
  Axiom mp_arrays_strategy2_correctness : mp_arrays_strategy2.

End mp_arrays_Strategy_Correct.
