Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Require Import PreluSpec.AvxChar.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Definition avx_char_strategy4 :=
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

Definition avx_char_strategy6 :=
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

Definition avx_char_strategy7 :=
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

Definition avx_char_strategy14 :=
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

Definition avx_char_strategy18 :=
  forall (l : (@list Z)) (p : Z) (n : Z),
    TT &&
    emp **
    ((CharArray.full p n l))
    |--
    (
    TT &&
    (“ (int8_list l) ”) &&
    emp **
    ((CharArray.full p n l))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition avx_char_strategy19 :=
  forall (n : Z) (p : Z) (l : (@list Z)),
    TT &&
    emp **
    ((CharArray.full p n l))
    |--
    (
    TT &&
    (“ ((Z.rem n 1) = 0) ”) &&
    emp **
    ((CharArray.full p n l))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition avx_char_strategy20 :=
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

Definition avx_char_strategy21 :=
  forall (q : Z) (n : Z) (p : Z) (l : (@list Z)),
    TT &&
    (“ (Z.le p q) ”) &&
    (“ (Z.le (Z.add q 1) (Z.add p n)) ”) &&
    emp **
    ((CharArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((CharArray.full p (Z.sub q p) (@sublist Z 0 (Z.sub q p) l))) **
    ((poly_store FET_char q (Znth (Z.sub q p) l  0))) **
    ((CharArray.full (Z.add q 1) (Z.sub (Z.add p n) (Z.add q 1)) (@sublist Z (Z.add (Z.sub q p) 1) n l)))
    ) ** (
    ALL (v : Z),
      TT &&
      emp **
      ((poly_store FET_char q v)) -*
      TT &&
      emp **
      ((poly_store FET_char q v))
      ).

Definition avx_char_strategy13 :=
  forall (q : Z) (p : Z) (n1 : Z) (n : Z) (n2 : Z) (l1 : (@list Z)) (l2 : (@list Z)),
    TT &&
    (“ (Z.le 0 n1) ”) &&
    (“ (Z.le 0 n2) ”) &&
    (“ (Z.le (Z.add n1 n2) n) ”) &&
    (“ (q = (Z.add p (Z.mul n1 (@sizeof_front_end_type FET_char)))) ”) &&
    emp **
    ((CharArray.full p n1 l1)) **
    ((CharArray.full q n2 l2))
    |--
    (
    TT &&
    emp **
    ((CharArray.full p (Z.add n1 n2) (@app Z l1 l2)))
    ) ** (
    ALL (l : (@list Z)),
      TT &&
      emp **
      ((CharArray.full p n l)) -*
      TT &&
      emp **
      ((CharArray.full p n l))
      ).

Definition avx_char_strategy15 :=
  forall (q : Z) (m : Z) (n : Z) (p : Z) (l : (@list Z)),
    TT &&
    (“ (Z.le 0 m) ”) &&
    (“ (Z.le p q) ”) &&
    (“ (Z.le (Z.add q m) (Z.add p n)) ”) &&
    emp **
    ((CharArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((CharArray.full p (Z.sub q p) (@sublist Z 0 (Z.sub q p) l))) **
    ((CharArray.full q m (@sublist Z (Z.sub q p) (Z.add (Z.sub q p) m) l))) **
    ((CharArray.full (Z.add q m) (Z.sub (Z.add p n) (Z.add q m)) (@sublist Z (Z.add (Z.sub q p) m) n l)))
    ) ** (
    ALL (l2 : (@list Z)),
      TT &&
      emp **
      ((CharArray.full q m l2)) -*
      TT &&
      emp **
      ((CharArray.full q m l2))
      ).

Definition avx_char_strategy22 :=
  forall (r : Z) (q : Z) (p : Z) (n1 : Z) (v : Z) (l1 : (@list Z)) (l2 : (@list Z)) (n2 : Z),
    TT &&
    (“ (q = (Z.add p n1)) ”) &&
    (“ (r = (Z.add q 1)) ”) &&
    emp **
    ((CharArray.full p n1 l1)) **
    ((poly_store FET_char q v)) **
    ((CharArray.full r n2 l2))
    |--
    (
    TT &&
    emp **
    ((CharArray.full p (Z.add (Z.add n1 1) n2) (@app Z l1 (@cons Z v l2))))
    ) ** (
    ALL (l : (@list Z)) (n : Z),
      TT &&
      emp **
      ((CharArray.full p n l)) -*
      TT &&
      emp **
      ((CharArray.full p n l))
      ).

Module Type avx_char_Strategy_Correct.

  Axiom avx_char_strategy4_correctness : avx_char_strategy4.
  Axiom avx_char_strategy6_correctness : avx_char_strategy6.
  Axiom avx_char_strategy7_correctness : avx_char_strategy7.
  Axiom avx_char_strategy14_correctness : avx_char_strategy14.
  Axiom avx_char_strategy18_correctness : avx_char_strategy18.
  Axiom avx_char_strategy19_correctness : avx_char_strategy19.
  Axiom avx_char_strategy20_correctness : avx_char_strategy20.
  Axiom avx_char_strategy21_correctness : avx_char_strategy21.
  Axiom avx_char_strategy13_correctness : avx_char_strategy13.
  Axiom avx_char_strategy15_correctness : avx_char_strategy15.
  Axiom avx_char_strategy22_correctness : avx_char_strategy22.

End avx_char_Strategy_Correct.
