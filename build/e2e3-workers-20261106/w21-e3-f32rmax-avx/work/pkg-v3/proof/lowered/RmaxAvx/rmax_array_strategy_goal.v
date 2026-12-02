Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Require Import RmaxF32.LaneBase.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Definition rmax_array_strategy1 :=
  forall (n1 : Z) (n2 : Z) (p : Z) (q : Z) (l1 : (@list fp32)),
    TT &&
    (“ (q = p) ”) &&
    (“ (n1 = n2) ”) &&
    emp **
    ((FloatArray.full p n1 l1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (l2 : (@list fp32)),
      TT &&
      (“ (l1 = l2) ”) &&
      emp -*
      TT &&
      emp **
      ((FloatArray.full q n2 l2))
      ).

Definition rmax_array_strategy3 :=
  forall (n : Z),
    TT &&
    (“ (n = 0) ”) &&
    emp
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (l : (@list fp32)) (p : Z),
      TT &&
      (“ (l = (@nil fp32)) ”) &&
      emp -*
      TT &&
      emp **
      ((FloatArray.full p n l))
      ).

Definition rmax_array_strategy4 :=
  forall (n1 : Z) (n2 : Z) (p : Z) (q : Z),
    TT &&
    (“ (q = p) ”) &&
    (“ (n1 = n2) ”) &&
    emp **
    ((FloatArray.undef_full p n1))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((FloatArray.undef_full q n2))
    ).

Definition rmax_array_strategy6 :=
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
      ((FloatArray.undef_full p n))
      ).

Definition rmax_array_strategy10 :=
  forall (n : Z) (p : Z) (l : (@list fp32)),
    TT &&
    emp **
    ((FloatArray.full p n l))
    |--
    (
    TT &&
    (“ (Z.le 0 n) ”) &&
    emp **
    ((FloatArray.full p n l))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rmax_array_strategy11 :=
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

Definition rmax_array_strategy12 :=
  forall (q : Z) (p : Z) (x : fp32),
    TT &&
    (“ (q = (Z.add p (Z.mul 0 (@sizeof_front_end_type FET_float)))) ”) &&
    emp **
    ((store_float p x))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (y : fp32),
      TT &&
      (“ (x = y) ”) &&
      emp -*
      TT &&
      emp **
      ((store_float q y))
      ).

Definition rmax_array_strategy21 :=
  forall (i : Z) (n : Z) (q : Z) (p : Z) (l : (@list fp32)),
    TT &&
    (“ (q = p) ”) &&
    (“ (Z.le 0 i) ”) &&
    (“ (Z.lt i n) ”) &&
    emp **
    ((FloatArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((FloatArray.missing_i p i 0 n l))
    ) ** (
    ALL (v : fp32) (__default_fp32 : fp32),
      TT &&
      (“ (v = (Znth i l __default_fp32)) ”) &&
      emp -*
      TT &&
      emp **
      ((store_float (Z.add q (Z.mul i (@sizeof_front_end_type FET_float))) v))
      ).

Definition rmax_array_strategy22 :=
  forall (i : Z) (n : Z) (j : Z) (p : Z) (q : Z) (l : (@list fp32)) (__default_fp32 : fp32),
    TT &&
    (“ (q = p) ”) &&
    (“ (i = j) ”) &&
    (“ (Z.le 0 i) ”) &&
    (“ (Z.lt i n) ”) &&
    emp **
    ((FloatArray.missing_i p i 0 n l)) **
    ((store_float (Z.add q (Z.mul j (@sizeof_front_end_type FET_float))) (Znth i l __default_fp32)))
    |--
    (
    TT &&
    emp **
    ((FloatArray.full p n l))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition rmax_array_strategy2 :=
  forall (m : Z) (n : Z) (q : Z) (p : Z) (l : (@list fp32)),
    TT &&
    (“ (q = p) ”) &&
    (“ (Z.le 0 m) ”) &&
    (“ (Z.le m n) ”) &&
    emp **
    ((FloatArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((FloatArray.full p m (@sublist fp32 0 m l))) **
    ((FloatArray.full (Z.add p (Z.mul m (@sizeof_front_end_type FET_float))) (Z.sub n m) (@sublist fp32 m n l)))
    ) ** (
    ALL (l2 : (@list fp32)),
      TT &&
      emp **
      ((FloatArray.full q m l2)) -*
      TT &&
      emp **
      ((FloatArray.full q m l2))
      ).

Definition rmax_array_strategy5 :=
  forall (m : Z) (n : Z) (q : Z) (p : Z),
    TT &&
    (“ (q = p) ”) &&
    (“ (Z.le 0 m) ”) &&
    (“ (Z.le m n) ”) &&
    emp **
    ((FloatArray.undef_full p n))
    |--
    (
    TT &&
    emp **
    ((FloatArray.undef_full p m)) **
    ((FloatArray.undef_full (Z.add p (Z.mul m (@sizeof_front_end_type FET_float))) (Z.sub n m)))
    ) ** (
    TT &&
    emp **
    ((FloatArray.undef_full q m)) -*
    TT &&
    emp **
    ((FloatArray.undef_full q m))
    ).

Definition rmax_array_strategy9 :=
  forall (n : Z) (n2 : Z) (n1 : Z) (p : Z) (q : Z) (l1 : (@list fp32)) (l2 : (@list fp32)),
    TT &&
    (“ (Z.le 0 n1) ”) &&
    (“ (Z.le n1 n) ”) &&
    (“ (q = (Z.add p (Z.mul n1 (@sizeof_front_end_type FET_float)))) ”) &&
    (“ (n = (Z.add n1 n2)) ”) &&
    emp **
    ((FloatArray.full p n1 l1)) **
    ((FloatArray.full q n2 l2))
    |--
    (
    TT &&
    emp **
    ((FloatArray.full p n (@app fp32 l1 l2)))
    ) ** (
    ALL (l : (@list fp32)),
      TT &&
      emp **
      ((FloatArray.full p n l)) -*
      TT &&
      emp **
      ((FloatArray.full p n l))
      ).

Definition rmax_array_strategy7 :=
  forall (n : Z) (p : Z) (l : (@list fp32)),
    TT &&
    (“ (n = 0) ”) &&
    emp **
    ((FloatArray.full p n l))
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

Definition rmax_array_strategy8 :=
  forall (n : Z) (p : Z),
    TT &&
    (“ (n = 0) ”) &&
    emp **
    ((FloatArray.undef_full p n))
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

Module Type rmax_array_Strategy_Correct.

  Axiom rmax_array_strategy1_correctness : rmax_array_strategy1.
  Axiom rmax_array_strategy3_correctness : rmax_array_strategy3.
  Axiom rmax_array_strategy4_correctness : rmax_array_strategy4.
  Axiom rmax_array_strategy6_correctness : rmax_array_strategy6.
  Axiom rmax_array_strategy10_correctness : rmax_array_strategy10.
  Axiom rmax_array_strategy11_correctness : rmax_array_strategy11.
  Axiom rmax_array_strategy12_correctness : rmax_array_strategy12.
  Axiom rmax_array_strategy21_correctness : rmax_array_strategy21.
  Axiom rmax_array_strategy22_correctness : rmax_array_strategy22.
  Axiom rmax_array_strategy2_correctness : rmax_array_strategy2.
  Axiom rmax_array_strategy5_correctness : rmax_array_strategy5.
  Axiom rmax_array_strategy9_correctness : rmax_array_strategy9.
  Axiom rmax_array_strategy7_correctness : rmax_array_strategy7.
  Axiom rmax_array_strategy8_correctness : rmax_array_strategy8.

End rmax_array_Strategy_Correct.
