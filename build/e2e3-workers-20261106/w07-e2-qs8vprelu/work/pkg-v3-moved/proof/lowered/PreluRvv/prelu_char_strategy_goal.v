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

Definition prelu_char_strategy4 :=
  forall (p : Z) (l1 : (@list Z)) (n : Z),
    TT &&
    emp **
    ((CharArray.full p n l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (l2 : (@list Z)),
      TT &&
      (“ (l1 = l2) ”) &&
      emp -*
      TT &&
      emp **
      ((CharArray.full p n l2))
      ).

Definition prelu_char_strategy6 :=
  forall (n : Z) (p : Z) (l1 : (@list Z)),
    TT &&
    emp **
    ((CharArray.full p n l1))
    |--
    (
    TT &&
    (“ (Z.le 0 n) ”) &&
    emp **
    ((CharArray.full p n l1))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition prelu_char_strategy7 :=
  forall (n : Z),
    TT &&
    (“ (n = 0) ”) &&
    emp
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (l : (@list Z)) (p : Z),
      TT &&
      (“ (l = (@nil Z)) ”) &&
      emp -*
      TT &&
      emp **
      ((CharArray.full p n l))
      ).

Definition prelu_char_strategy14 :=
  forall (n1 : Z) (n2 : Z) (p : Z) (l1 : (@list Z)),
    TT &&
    (“ (n1 = n2) ”) &&
    emp **
    ((CharArray.full p n1 l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (l2 : (@list Z)),
      TT &&
      (“ (l1 = l2) ”) &&
      emp -*
      TT &&
      emp **
      ((CharArray.full p n2 l2))
      ).

Definition prelu_char_strategy12 :=
  forall (q : Z) (p : Z) (m : Z) (n : Z) (l : (@list Z)),
    TT &&
    (“ (Z.le 0 m) ”) &&
    (“ (Z.lt m n) ”) &&
    (“ (q = (Z.add p (Z.mul (Z.sub n m) (@sizeof_front_end_type FET_char)))) ”) &&
    emp **
    ((CharArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((CharArray.full p (Z.sub n m) (@sublist Z 0 (Z.sub n m) l))) **
    ((CharArray.full q m (@sublist Z (Z.sub n m) n l)))
    ) ** (
    ALL (l2 : (@list Z)),
      TT &&
      emp **
      ((CharArray.full q m l2)) -*
      TT &&
      emp **
      ((CharArray.full q m l2))
      ).

Definition prelu_char_strategy13 :=
  forall (n : Z) (n2 : Z) (n1 : Z) (p : Z) (q : Z) (l1 : (@list Z)) (l2 : (@list Z)),
    TT &&
    (“ (Z.le 0 n1) ”) &&
    (“ (Z.le n1 n) ”) &&
    (“ (q = (Z.add p (Z.mul n1 (@sizeof_front_end_type FET_char)))) ”) &&
    (“ (n = (Z.add n1 n2)) ”) &&
    emp **
    ((CharArray.full p n1 l1)) **
    ((CharArray.full q n2 l2))
    |--
    (
    TT &&
    emp **
    ((CharArray.full p n (@app Z l1 l2)))
    ) ** (
    ALL (l : (@list Z)),
      TT &&
      emp **
      ((CharArray.full p n l)) -*
      TT &&
      emp **
      ((CharArray.full p n l))
      ).

Module Type prelu_char_Strategy_Correct.

  Axiom prelu_char_strategy4_correctness : prelu_char_strategy4.
  Axiom prelu_char_strategy6_correctness : prelu_char_strategy6.
  Axiom prelu_char_strategy7_correctness : prelu_char_strategy7.
  Axiom prelu_char_strategy14_correctness : prelu_char_strategy14.
  Axiom prelu_char_strategy12_correctness : prelu_char_strategy12.
  Axiom prelu_char_strategy13_correctness : prelu_char_strategy13.

End prelu_char_Strategy_Correct.
