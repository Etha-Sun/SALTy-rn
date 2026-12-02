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

Definition avx2_strategy1 :=
  forall (i : Z) (n : Z) (p : Z) (l : (@list Z)),
    TT &&
    (“ (Z.le 0 i) ”) &&
    (“ (Z.lt i n) ”) &&
    emp **
    ((UCharArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((UCharArray.missing_i p i 0 n l))
    ) ** (
    ALL (v : Z),
      TT &&
      (“ (v = (Znth i l  0)) ”) &&
      emp -*
      TT &&
      emp **
      ((poly_store FET_uchar (Z.add p (Z.mul i (@sizeof_front_end_type FET_uchar))) v))
      ).

Definition avx2_strategy4 :=
  forall (p : Z) (l1 : (@list Z)) (n : Z),
    TT &&
    emp **
    ((UCharArray.full p n l1))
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
      ((UCharArray.full p n l2))
      ).

Definition avx2_strategy5 :=
  forall (p : Z) (v : Z) (l : (@list Z)) (n : Z) (i : Z),
    TT &&
    emp **
    ((UCharArray.missing_i p i v n l))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((UCharArray.missing_i p i v n l))
    ).

Definition avx2_strategy6 :=
  forall (n : Z) (p : Z) (l1 : (@list Z)),
    TT &&
    emp **
    ((UCharArray.full p n l1))
    |--
    (
    TT &&
    (“ (Z.le 0 n) ”) &&
    emp **
    ((UCharArray.full p n l1))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition avx2_strategy7 :=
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

Definition avx2_strategy8 :=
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
      ((UCharArray.undef_full p r)) -*
      TT &&
      emp **
      ((UCharArray.undef_seg p l r))
      ).

Definition avx2_strategy9 :=
  forall (i : Z) (n : Z) (l : Z) (p : Z),
    TT &&
    (“ (Z.le l i) ”) &&
    (“ (Z.lt i n) ”) &&
    emp **
    ((UCharArray.undef_seg p l n))
    |--
    (
    TT &&
    emp **
    ((UCharArray.undef_missing_i p i l n))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((poly_undef_store FET_uchar (Z.add p (Z.mul i (@sizeof_front_end_type FET_uchar)))))
    ).

Definition avx2_strategy21 :=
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

Definition avx2_strategy22 :=
  forall (p : Z) (l : (@list Z)) (n : Z),
    TT &&
    emp **
    ((UInt64Array.full p n l))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((UInt64Array.undef_full p n))
    ).

Definition avx2_strategy2 :=
  forall (i : Z) (n : Z) (l : (@list Z)) (p : Z),
    TT &&
    (“ (Z.le 0 i) ”) &&
    (“ (Z.lt i n) ”) &&
    emp **
    ((UCharArray.missing_i p i 0 n l)) **
    ((poly_store FET_uchar (Z.add p (Z.mul i (@sizeof_front_end_type FET_uchar))) (Znth i l  0)))
    |--
    (
    TT &&
    emp **
    ((UCharArray.full p n l))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition avx2_strategy11 :=
  forall (r : Z) (n : Z) (l : Z) (p : Z),
    TT &&
    (“ (l = r) ”) &&
    (“ (Z.lt r n) ”) &&
    emp **
    ((UCharArray.undef_missing_i p l r n))
    |--
    (
    TT &&
    emp **
    ((UCharArray.undef_seg p (Z.add l 1) n))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition avx2_strategy12 :=
  forall (q : Z) (p : Z) (m : Z) (n : Z) (l : (@list Z)),
    TT &&
    (“ (Z.le 0 m) ”) &&
    (“ (Z.lt m n) ”) &&
    (“ (q = (Z.add p (Z.mul (Z.sub n m) (@sizeof_front_end_type FET_uchar)))) ”) &&
    emp **
    ((UCharArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((UCharArray.full p (Z.sub n m) (@sublist Z 0 (Z.sub n m) l))) **
    ((UCharArray.full q m (@sublist Z (Z.sub n m) n l)))
    ) ** (
    ALL (l2 : (@list Z)),
      TT &&
      emp **
      ((UCharArray.full q m l2)) -*
      TT &&
      emp **
      ((UCharArray.full q m l2))
      ).

Definition avx2_strategy13 :=
  forall (n : Z) (n2 : Z) (n1 : Z) (p : Z) (q : Z) (l1 : (@list Z)) (l2 : (@list Z)),
    TT &&
    (“ (Z.le 0 n1) ”) &&
    (“ (Z.le n1 n) ”) &&
    (“ (q = (Z.add p (Z.mul n1 (@sizeof_front_end_type FET_uchar)))) ”) &&
    (“ (n = (Z.add n1 n2)) ”) &&
    emp **
    ((UCharArray.full p n1 l1)) **
    ((UCharArray.full q n2 l2))
    |--
    (
    TT &&
    emp **
    ((UCharArray.full p n (@app Z l1 l2)))
    ) ** (
    ALL (l : (@list Z)),
      TT &&
      emp **
      ((UCharArray.full p n l)) -*
      TT &&
      emp **
      ((UCharArray.full p n l))
      ).

Definition avx2_strategy14 :=
  forall (i : Z) (v : Z) (p : Z),
    TT &&
    (“ (i = 0) ”) &&
    emp **
    ((poly_store FET_uchar p v))
    |--
    (
    TT &&
    emp **
    ((poly_store FET_uchar (Z.add p (Z.mul i (@sizeof_front_end_type FET_uchar))) v))
    ) ** (
    ALL (w : Z),
      TT &&
      emp **
      ((poly_store FET_uchar (Z.add p (Z.mul i (@sizeof_front_end_type FET_uchar))) w)) -*
      TT &&
      emp **
      ((poly_store FET_uchar (Z.add p (Z.mul i (@sizeof_front_end_type FET_uchar))) w))
      ).

Definition avx2_strategy15 :=
  forall (n : Z) (m : Z) (p : Z) (l1 : (@list Z)),
    TT &&
    (“ (n = m) ”) &&
    emp **
    ((UCharArray.full p n l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (l2 : (@list Z)),
      TT &&
      (“ (n = m) ”) &&
      (“ (l1 = l2) ”) &&
      emp -*
      TT &&
      emp **
      ((UCharArray.full p m l2))
      ).

Definition avx2_strategy16 :=
  forall (n : Z) (m : Z) (q : Z) (p : Z),
    TT &&
    (“ (p = q) ”) &&
    (“ (n = m) ”) &&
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
    emp **
    ((UCharArray.undef_full q m))
    ).

Definition avx2_strategy23 :=
  forall (p : Z) (q : Z) (n : Z),
    TT &&
    (“ (p = q) ”) &&
    emp **
    ((UCharArray.undef_full p n))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (m : Z),
      TT &&
      (“ (n = m) ”) &&
      emp -*
      TT &&
      emp **
      ((UCharArray.undef_full q m))
      ).

Definition avx2_strategy17 :=
  forall (k : Z) (n : Z) (p : Z) (q : Z) (l : (@list Z)),
    TT &&
    (“ (p = q) ”) &&
    (“ (Z.le 0 k) ”) &&
    (“ (Z.le k n) ”) &&
    emp **
    ((UCharArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((UCharArray.full q k (@sublist Z 0 k l))) **
    ((UCharArray.full (Z.add q (Z.mul k (@sizeof_front_end_type FET_uchar))) (Z.sub n k) (@sublist Z k n l)))
    ) ** (
    ALL (l2 : (@list Z)),
      TT &&
      emp **
      ((UCharArray.full q k l2)) -*
      TT &&
      emp **
      ((UCharArray.full q k l2))
      ).

Definition avx2_strategy19 :=
  forall (n : Z) (q : Z) (p : Z),
    TT &&
    (“ (p = q) ”) &&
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

Definition avx2_strategy24 :=
  forall (q : Z) (p : Z) (n1 : Z) (n : Z) (n2 : Z) (l1 : (@list Z)) (l2 : (@list Z)),
    TT &&
    (“ (Z.le 0 n1) ”) &&
    (“ (Z.le 0 n2) ”) &&
    (“ (Z.lt (Z.add n1 n2) n) ”) &&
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
    ALL (l : (@list Z)),
      TT &&
      emp **
      ((UCharArray.full p n l)) -*
      TT &&
      emp **
      ((UCharArray.full p n l))
      ).

Definition avx2_strategy3 :=
  forall (i : Z) (n : Z) (l : (@list Z)) (v : Z) (p : Z),
    TT &&
    (“ (Z.le 0 i) ”) &&
    (“ (Z.lt i n) ”) &&
    emp **
    ((UCharArray.missing_i p i 0 n l)) **
    ((poly_store FET_uchar (Z.add p (Z.mul i (@sizeof_front_end_type FET_uchar))) v))
    |--
    (
    TT &&
    emp **
    ((UCharArray.full p n (@replace_Znth Z i v l)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition avx2_strategy10 :=
  forall (i : Z) (n : Z) (l : (@list Z)) (v : Z) (p : Z),
    TT &&
    (“ (i = n) ”) &&
    emp **
    ((UCharArray.full p n l)) **
    ((poly_store FET_uchar (Z.add p (Z.mul i (@sizeof_front_end_type FET_uchar))) v))
    |--
    (
    TT &&
    emp **
    ((UCharArray.full p (Z.add n 1) (@app Z l (@cons Z v (@nil Z)))))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition avx2_strategy20 :=
  forall (q : Z) (p : Z) (n : Z) (l : (@list Z)) (v : Z),
    TT &&
    (“ (q = (Z.add p (Z.mul n (@sizeof_front_end_type FET_uchar)))) ”) &&
    emp **
    ((UCharArray.full p n l)) **
    ((poly_store FET_uchar q v))
    |--
    (
    TT &&
    emp **
    ((UCharArray.full p (Z.add n 1) (@app Z l (@cons Z v (@nil Z)))))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Module Type avx2_Strategy_Correct.

  Axiom avx2_strategy1_correctness : avx2_strategy1.
  Axiom avx2_strategy4_correctness : avx2_strategy4.
  Axiom avx2_strategy5_correctness : avx2_strategy5.
  Axiom avx2_strategy6_correctness : avx2_strategy6.
  Axiom avx2_strategy7_correctness : avx2_strategy7.
  Axiom avx2_strategy8_correctness : avx2_strategy8.
  Axiom avx2_strategy9_correctness : avx2_strategy9.
  Axiom avx2_strategy21_correctness : avx2_strategy21.
  Axiom avx2_strategy22_correctness : avx2_strategy22.
  Axiom avx2_strategy2_correctness : avx2_strategy2.
  Axiom avx2_strategy11_correctness : avx2_strategy11.
  Axiom avx2_strategy12_correctness : avx2_strategy12.
  Axiom avx2_strategy13_correctness : avx2_strategy13.
  Axiom avx2_strategy14_correctness : avx2_strategy14.
  Axiom avx2_strategy15_correctness : avx2_strategy15.
  Axiom avx2_strategy16_correctness : avx2_strategy16.
  Axiom avx2_strategy23_correctness : avx2_strategy23.
  Axiom avx2_strategy17_correctness : avx2_strategy17.
  Axiom avx2_strategy19_correctness : avx2_strategy19.
  Axiom avx2_strategy24_correctness : avx2_strategy24.
  Axiom avx2_strategy3_correctness : avx2_strategy3.
  Axiom avx2_strategy10_correctness : avx2_strategy10.
  Axiom avx2_strategy20_correctness : avx2_strategy20.

End avx2_Strategy_Correct.
