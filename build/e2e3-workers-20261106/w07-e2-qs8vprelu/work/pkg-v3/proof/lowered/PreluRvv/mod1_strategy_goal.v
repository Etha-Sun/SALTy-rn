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
  forall (x : Z) (p : Z),
    TT &&
    emp **
    ((poly_store FET_uint64 p x))
    |--
    (
    TT &&
    (“ ((Z.rem x 1) = 0) ”) &&
    emp **
    ((poly_store FET_uint64 p x))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Module Type mod1_Strategy_Correct.

  Axiom mod1_strategy1_correctness : mod1_strategy1.

End mod1_Strategy_Correct.
