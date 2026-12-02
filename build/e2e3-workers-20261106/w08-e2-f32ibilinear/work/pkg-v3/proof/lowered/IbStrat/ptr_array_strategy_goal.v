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

Definition ptr_array_strategy3 :=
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
      ((PtrArray.full p n l))
      ).

Definition ptr_array_strategy4 :=
  forall (n1 : Z) (n2 : Z) (p : Z) (q : Z) (l1 : (@list Z)),
    TT &&
    (“ (q = p) ”) &&
    (“ (n1 = n2) ”) &&
    emp **
    ((PtrArray.full p n1 l1))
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
      ((PtrArray.full q n2 l2))
      ).

Definition ptr_array_strategy1 :=
  forall (q : Z) (p : Z) (m : Z) (n : Z) (l : (@list Z)),
    TT &&
    (“ (Z.le 0 m) ”) &&
    (“ (Z.lt m n) ”) &&
    (“ (q = (Z.add p (Z.mul (Z.sub n m) (@sizeof_front_end_type FET_ptr)))) ”) &&
    emp **
    ((PtrArray.full p n l))
    |--
    (
    TT &&
    emp **
    ((PtrArray.full p (Z.sub n m) (@sublist Z 0 (Z.sub n m) l))) **
    ((PtrArray.full q m (@sublist Z (Z.sub n m) n l)))
    ) ** (
    ALL (l2 : (@list Z)),
      TT &&
      emp **
      ((PtrArray.full q m l2)) -*
      TT &&
      emp **
      ((PtrArray.full q m l2))
      ).

Definition ptr_array_strategy2 :=
  forall (n : Z) (n2 : Z) (n1 : Z) (p : Z) (q : Z) (l1 : (@list Z)) (l2 : (@list Z)),
    TT &&
    (“ (Z.le 0 n1) ”) &&
    (“ (Z.le n1 n) ”) &&
    (“ (q = (Z.add p (Z.mul n1 (@sizeof_front_end_type FET_ptr)))) ”) &&
    (“ (n = (Z.add n1 n2)) ”) &&
    emp **
    ((PtrArray.full p n1 l1)) **
    ((PtrArray.full q n2 l2))
    |--
    (
    TT &&
    emp **
    ((PtrArray.full p n (@app Z l1 l2)))
    ) ** (
    ALL (l : (@list Z)),
      TT &&
      emp **
      ((PtrArray.full p n l)) -*
      TT &&
      emp **
      ((PtrArray.full p n l))
      ).

Module Type ptr_array_Strategy_Correct.

  Axiom ptr_array_strategy3_correctness : ptr_array_strategy3.
  Axiom ptr_array_strategy4_correctness : ptr_array_strategy4.
  Axiom ptr_array_strategy1_correctness : ptr_array_strategy1.
  Axiom ptr_array_strategy2_correctness : ptr_array_strategy2.

End ptr_array_Strategy_Correct.
