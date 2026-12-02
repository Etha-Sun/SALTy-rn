Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Require Import VclampSpec.VclampSpec.
Require Import VclampAvx.AvxModel.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Definition bytes_u8_strategy12 :=
  forall (b : Z) (p : Z) (a : Z) (n : Z),
    TT &&
    emp **
    ((UCharArray.undef_full (Z.add (Z.add p (Z.mul a (@sizeof_front_end_type FET_uchar))) (Z.mul b (@sizeof_front_end_type FET_uchar))) n))
    |--
    (
    TT &&
    emp **
    ((UCharArray.undef_full (Z.add p (Z.mul (Z.add a b) (@sizeof_front_end_type FET_uchar))) n))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition bytes_u8_strategy13 :=
  forall (b : Z) (p : Z) (a : Z) (l : (@list Z)) (n : Z),
    TT &&
    emp **
    ((UCharArray.full (Z.add (Z.add p (Z.mul a (@sizeof_front_end_type FET_uchar))) (Z.mul b (@sizeof_front_end_type FET_uchar))) n l))
    |--
    (
    TT &&
    emp **
    ((UCharArray.full (Z.add p (Z.mul (Z.add a b) (@sizeof_front_end_type FET_uchar))) n l))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition bytes_u8_strategy14 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (a : Z) (b : Z) (p : Z) (n : Z),
    TT &&
    emp **
    ((UCharArray.undef_full (Z.add p (Z.mul (Z.add a b) (@sizeof_front_end_type FET_uchar))) n)) -*
    TT &&
    emp **
    ((UCharArray.undef_full (Z.add (Z.add p (Z.mul a (@sizeof_front_end_type FET_uchar))) (Z.mul b (@sizeof_front_end_type FET_uchar))) n))
    ).

Definition bytes_u8_strategy15 :=
  TT &&
  emp
  |--
  (
  TT &&
  emp
  ) ** (
  ALL (a : Z) (b : Z) (p : Z) (l : (@list Z)) (n : Z),
    TT &&
    emp **
    ((UCharArray.full (Z.add p (Z.mul (Z.add a b) (@sizeof_front_end_type FET_uchar))) n l)) -*
    TT &&
    emp **
    ((UCharArray.full (Z.add (Z.add p (Z.mul a (@sizeof_front_end_type FET_uchar))) (Z.mul b (@sizeof_front_end_type FET_uchar))) n l))
    ).

Definition bytes_u8_strategy1 :=
  forall (n1 : Z) (n2 : Z) (p : Z) (q : Z) (l1 : (@list Z)),
    TT &&
    (“ (q = p) ”) &&
    (“ (n1 = n2) ”) &&
    emp **
    ((UCharArray.full p n1 l1))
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
      ((UCharArray.full q n2 l2))
      ).

Definition bytes_u8_strategy3 :=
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
      ((UCharArray.full p n l))
      ).

Definition bytes_u8_strategy4 :=
  forall (n1 : Z) (n2 : Z) (p : Z) (q : Z),
    TT &&
    (“ (q = p) ”) &&
    (“ (n1 = n2) ”) &&
    emp **
    ((UCharArray.undef_full p n1))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((UCharArray.undef_full q n2))
    ).

Definition bytes_u8_strategy6 :=
  forall (n : Z),
    TT &&
    (“ (n = 0) ”) &&
    emp
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (p : Z),
      TT &&
      emp -*
      TT &&
      emp **
      ((UCharArray.undef_full p n))
      ).

Definition bytes_u8_strategy10 :=
  forall (n : Z) (p : Z) (l : (@list Z)),
    TT &&
    emp **
    ((UCharArray.full p n l))
    |--
    (
    TT &&
    (“ (Z.le 0 n) ”) &&
    emp **
    ((UCharArray.full p n l))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition bytes_u8_strategy16 :=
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

Definition bytes_u8_strategy17 :=
  forall (n : Z) (p : Z) (q : Z),
    TT &&
    (“ (q = p) ”) &&
    (“ (Z.le 1 n) ”) &&
    emp **
    ((UCharArray.undef_full p n))
    |--
    (
    TT &&
    emp **
    ((UCharArray.undef_full (Z.add p (Z.mul 1 (@sizeof_front_end_type FET_uchar))) (Z.sub n 1)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((poly_undef_store FET_uchar q))
    ).

Definition bytes_u8_strategy18 :=
  forall (v : Z) (p : Z),
    TT &&
    emp **
    ((poly_store FET_uchar p v))
    |--
    (
    TT &&
    emp **
    ((UCharArray.full p 1 (@cons Z v (@nil Z))))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition bytes_u8_strategy2 :=
  forall (m : Z) (n : Z) (q : Z) (p : Z) (l : (@list Z)),
    TT &&
    (“ (q = p) ”) &&
    (“ (Z.le 0 m) ”) &&
    (“ (Z.le m n) ”) &&
    emp **
    ((UCharArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((UCharArray.full p m (@sublist Z 0 m l))) **
    ((UCharArray.full (Z.add p (Z.mul m (@sizeof_front_end_type FET_uchar))) (Z.sub n m) (@sublist Z m n l)))
    ) ** (
    ALL (l2 : (@list Z)),
      TT &&
      emp **
      ((UCharArray.full q m l2)) -*
      TT &&
      emp **
      ((UCharArray.full q m l2))
      ).

Definition bytes_u8_strategy5 :=
  forall (m : Z) (n : Z) (q : Z) (p : Z),
    TT &&
    (“ (q = p) ”) &&
    (“ (Z.le 0 m) ”) &&
    (“ (Z.le m n) ”) &&
    emp **
    ((UCharArray.undef_full p n))
    |--
    (
    TT &&
    emp **
    ((UCharArray.undef_full p m)) **
    ((UCharArray.undef_full (Z.add p (Z.mul m (@sizeof_front_end_type FET_uchar))) (Z.sub n m)))
    ) ** (
    TT &&
    emp **
    ((UCharArray.undef_full q m)) -*
    TT &&
    emp **
    ((UCharArray.undef_full q m))
    ).

Definition bytes_u8_strategy9 :=
  forall (q : Z) (p : Z) (n1 : Z) (l1 : (@list Z)) (l2 : (@list Z)) (n2 : Z),
    TT &&
    (“ (Z.le 0 n1) ”) &&
    (“ (q = (Z.add p (Z.mul n1 (@sizeof_front_end_type FET_uchar)))) ”) &&
    emp **
    ((UCharArray.full p n1 l1)) **
    ((UCharArray.full q n2 l2))
    |--
    (
    TT &&
    emp **
    ((UCharArray.full p (Z.add n1 n2) (@app Z l1 l2)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition bytes_u8_strategy7 :=
  forall (n : Z) (p : Z) (l : (@list Z)),
    TT &&
    (“ (n = 0) ”) &&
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
    emp
    ).

Definition bytes_u8_strategy8 :=
  forall (n : Z) (p : Z),
    TT &&
    (“ (n = 0) ”) &&
    emp **
    ((UCharArray.undef_full p n))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Module Type bytes_u8_Strategy_Correct.

  Axiom bytes_u8_strategy12_correctness : bytes_u8_strategy12.
  Axiom bytes_u8_strategy13_correctness : bytes_u8_strategy13.
  Axiom bytes_u8_strategy14_correctness : bytes_u8_strategy14.
  Axiom bytes_u8_strategy15_correctness : bytes_u8_strategy15.
  Axiom bytes_u8_strategy1_correctness : bytes_u8_strategy1.
  Axiom bytes_u8_strategy3_correctness : bytes_u8_strategy3.
  Axiom bytes_u8_strategy4_correctness : bytes_u8_strategy4.
  Axiom bytes_u8_strategy6_correctness : bytes_u8_strategy6.
  Axiom bytes_u8_strategy10_correctness : bytes_u8_strategy10.
  Axiom bytes_u8_strategy16_correctness : bytes_u8_strategy16.
  Axiom bytes_u8_strategy17_correctness : bytes_u8_strategy17.
  Axiom bytes_u8_strategy18_correctness : bytes_u8_strategy18.
  Axiom bytes_u8_strategy2_correctness : bytes_u8_strategy2.
  Axiom bytes_u8_strategy5_correctness : bytes_u8_strategy5.
  Axiom bytes_u8_strategy9_correctness : bytes_u8_strategy9.
  Axiom bytes_u8_strategy7_correctness : bytes_u8_strategy7.
  Axiom bytes_u8_strategy8_correctness : bytes_u8_strategy8.

End bytes_u8_Strategy_Correct.
