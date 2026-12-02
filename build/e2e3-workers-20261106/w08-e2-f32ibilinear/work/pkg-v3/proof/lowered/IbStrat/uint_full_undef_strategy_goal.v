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

Definition uint_full_undef_strategy1 :=
  forall (n1 : Z) (n2 : Z) (p : Z) (q : Z) (l : (@list Z)),
    TT &&
    (“ (q = p) ”) &&
    (“ (n1 = n2) ”) &&
    emp **
    ((UIntArray.full p n1 l))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((UIntArray.undef_full q n2))
    ).

Module Type uint_full_undef_Strategy_Correct.

  Axiom uint_full_undef_strategy1_correctness : uint_full_undef_strategy1.

End uint_full_undef_Strategy_Correct.
