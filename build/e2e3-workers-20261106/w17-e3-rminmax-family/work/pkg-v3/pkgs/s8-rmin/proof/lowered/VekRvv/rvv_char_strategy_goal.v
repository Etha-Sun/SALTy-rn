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

Definition rvv_char_strategy1 :=
  forall (i : Z) (n : Z) (p : Z) (l : (@list Z)),
    TT &&
    (“ (Z.le 0 i) ”) &&
    (“ (Z.lt i n) ”) &&
    emp **
    ((CharArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((CharArray.missing_i p i 0 n l))
    ) ** (
    ALL (v : Z),
      TT &&
      (“ (v = (Znth i l  0)) ”) &&
      emp -*
      TT &&
      emp **
      ((poly_store FET_char (Z.add p (Z.mul i (@sizeof_front_end_type FET_char))) v))
      ).

Definition rvv_char_strategy4 :=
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

Definition rvv_char_strategy5 :=
  forall (p : Z) (v : Z) (l : (@list Z)) (n : Z) (i : Z),
    TT &&
    emp **
    ((CharArray.missing_i p i v n l))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((CharArray.missing_i p i v n l))
    ).

Definition rvv_char_strategy6 :=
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

Definition rvv_char_strategy7 :=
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

Definition rvv_char_strategy8 :=
  forall (l : Z),
    TT &&
    (“ (l = 0) ”) &&
    emp
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (p : Z) (r : Z),
      TT &&
      emp **
      ((CharArray.undef_full p r)) -*
      TT &&
      emp **
      ((CharArray.undef_seg p l r))
      ).

Definition rvv_char_strategy9 :=
  forall (i : Z) (n : Z) (l : Z) (p : Z),
    TT &&
    (“ (Z.le l i) ”) &&
    (“ (Z.lt i n) ”) &&
    emp **
    ((CharArray.undef_seg p l n))
    |--
    (
    TT &&
    emp **
    ((CharArray.undef_missing_i p i l n))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((poly_undef_store FET_char (Z.add p (Z.mul i (@sizeof_front_end_type FET_char)))))
    ).

Definition rvv_char_strategy15 :=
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

Definition rvv_char_strategy2 :=
  forall (i : Z) (n : Z) (l : (@list Z)) (p : Z),
    TT &&
    (“ (Z.le 0 i) ”) &&
    (“ (Z.lt i n) ”) &&
    emp **
    ((CharArray.missing_i p i 0 n l)) **
    ((poly_store FET_char (Z.add p (Z.mul i (@sizeof_front_end_type FET_char))) (Znth i l  0)))
    |--
    (
    TT &&
    emp **
    ((CharArray.full p n l))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rvv_char_strategy11 :=
  forall (r : Z) (n : Z) (l : Z) (p : Z),
    TT &&
    (“ (l = r) ”) &&
    (“ (Z.lt r n) ”) &&
    emp **
    ((CharArray.undef_missing_i p l r n))
    |--
    (
    TT &&
    emp **
    ((CharArray.undef_seg p (Z.add l 1) n))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rvv_char_strategy12 :=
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

Definition rvv_char_strategy13 :=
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

Definition rvv_char_strategy14 :=
  forall (i : Z) (v : Z) (p : Z),
    TT &&
    (“ (i = 0) ”) &&
    emp **
    ((poly_store FET_char p v))
    |--
    (
    TT &&
    emp **
    ((poly_store FET_char (Z.add p (Z.mul i (@sizeof_front_end_type FET_char))) v))
    ) ** (
    ALL (w : Z),
      TT &&
      emp **
      ((poly_store FET_char (Z.add p (Z.mul i (@sizeof_front_end_type FET_char))) w)) -*
      TT &&
      emp **
      ((poly_store FET_char (Z.add p (Z.mul i (@sizeof_front_end_type FET_char))) w))
      ).

Definition rvv_char_strategy3 :=
  forall (i : Z) (n : Z) (l : (@list Z)) (v : Z) (p : Z),
    TT &&
    (“ (Z.le 0 i) ”) &&
    (“ (Z.lt i n) ”) &&
    emp **
    ((CharArray.missing_i p i 0 n l)) **
    ((poly_store FET_char (Z.add p (Z.mul i (@sizeof_front_end_type FET_char))) v))
    |--
    (
    TT &&
    emp **
    ((CharArray.full p n (@replace_Znth Z i v l)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rvv_char_strategy10 :=
  forall (i : Z) (n : Z) (l : (@list Z)) (v : Z) (p : Z),
    TT &&
    (“ (i = n) ”) &&
    emp **
    ((CharArray.full p n l)) **
    ((poly_store FET_char (Z.add p (Z.mul i (@sizeof_front_end_type FET_char))) v))
    |--
    (
    TT &&
    emp **
    ((CharArray.full p (Z.add n 1) (@app Z l (@cons Z v (@nil Z)))))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Module Type rvv_char_Strategy_Correct.

  Axiom rvv_char_strategy1_correctness : rvv_char_strategy1.
  Axiom rvv_char_strategy4_correctness : rvv_char_strategy4.
  Axiom rvv_char_strategy5_correctness : rvv_char_strategy5.
  Axiom rvv_char_strategy6_correctness : rvv_char_strategy6.
  Axiom rvv_char_strategy7_correctness : rvv_char_strategy7.
  Axiom rvv_char_strategy8_correctness : rvv_char_strategy8.
  Axiom rvv_char_strategy9_correctness : rvv_char_strategy9.
  Axiom rvv_char_strategy15_correctness : rvv_char_strategy15.
  Axiom rvv_char_strategy2_correctness : rvv_char_strategy2.
  Axiom rvv_char_strategy11_correctness : rvv_char_strategy11.
  Axiom rvv_char_strategy12_correctness : rvv_char_strategy12.
  Axiom rvv_char_strategy13_correctness : rvv_char_strategy13.
  Axiom rvv_char_strategy14_correctness : rvv_char_strategy14.
  Axiom rvv_char_strategy3_correctness : rvv_char_strategy3.
  Axiom rvv_char_strategy10_correctness : rvv_char_strategy10.

End rvv_char_Strategy_Correct.
