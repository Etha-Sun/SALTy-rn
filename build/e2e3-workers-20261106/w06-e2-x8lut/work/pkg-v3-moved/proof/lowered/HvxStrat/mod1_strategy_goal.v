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

Definition mod1_strategy1 :=
  forall (n : Z) (p : Z),
    TT &&
    emp **
    ((UCharArray.undef_full p n))
    |--
    (
    TT &&
    (“ ((Z.rem n 1) = 0) ”) &&
    emp **
    ((UCharArray.undef_full p n))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Module Type mod1_Strategy_Correct.

  Axiom mod1_strategy1_correctness : mod1_strategy1.

End mod1_Strategy_Correct.
