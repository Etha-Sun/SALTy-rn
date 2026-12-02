Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Require Import IbSpec.IbSpec.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Definition float_array_strategy1 :=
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

Definition float_array_strategy3 :=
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

Definition float_array_strategy4 :=
  forall (n1 : Z) (n2 : Z) (p : Z) (q : Z) (l1 : (@list fp32)),
    TT &&
    (“ (q = p) ”) &&
    (“ (n1 = n2) ”) &&
    emp **
    ((InFloatArray.full p n1 l1))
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
      ((InFloatArray.full q n2 l2))
      ).

Definition float_array_strategy5 :=
  forall (n1 : Z) (n2 : Z) (p : Z) (q : Z) (l1 : (@list fp32)),
    TT &&
    (“ (q = p) ”) &&
    (“ (n1 = n2) ”) &&
    emp **
    ((OutFloatArray.full p n1 l1))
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
      ((OutFloatArray.full q n2 l2))
      ).

Definition float_array_strategy8 :=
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

Definition float_array_strategy2 :=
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

Definition float_array_strategy6 :=
  forall (q : Z) (p : Z) (m : Z) (n : Z) (l : (@list fp32)),
    TT &&
    (“ (Z.le 0 m) ”) &&
    (“ (Z.lt m n) ”) &&
    (“ (q = (Z.add p (Z.mul (Z.sub n m) (@sizeof_front_end_type FET_float)))) ”) &&
    emp **
    ((FloatArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((FloatArray.full p (Z.sub n m) (@sublist fp32 0 (Z.sub n m) l))) **
    ((FloatArray.full q m (@sublist fp32 (Z.sub n m) n l)))
    ) ** (
    ALL (l2 : (@list fp32)),
      TT &&
      emp **
      ((FloatArray.full q m l2)) -*
      TT &&
      emp **
      ((FloatArray.full q m l2))
      ).

Definition float_array_strategy7 :=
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

Module Type float_array_Strategy_Correct.

  Axiom float_array_strategy1_correctness : float_array_strategy1.
  Axiom float_array_strategy3_correctness : float_array_strategy3.
  Axiom float_array_strategy4_correctness : float_array_strategy4.
  Axiom float_array_strategy5_correctness : float_array_strategy5.
  Axiom float_array_strategy8_correctness : float_array_strategy8.
  Axiom float_array_strategy2_correctness : float_array_strategy2.
  Axiom float_array_strategy6_correctness : float_array_strategy6.
  Axiom float_array_strategy7_correctness : float_array_strategy7.

End float_array_Strategy_Correct.
