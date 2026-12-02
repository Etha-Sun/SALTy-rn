Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Require Import X86Lib.X86Base.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Definition mp_arrays_strategy1 :=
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

Definition mp_arrays_strategy2 :=
  forall (p : Z) (l : (@list Z)) (n : Z),
    TT &&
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
    emp **
    ((UCharArray.undef_full p n))
    ).

Definition mp_arrays_strategy3 :=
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
    ((CharArray.mixed_full p n ( some_all l)))
    ).

Definition mp_arrays_strategy4 :=
  forall (p : Z) (l : (@list Z)) (n : Z),
    TT &&
    emp **
    ((CharArray.mixed_full p n ( some_all l)))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((CharArray.full p n l))
    ).

Definition mp_arrays_strategy5 :=
  forall (p : Z) (S : (@list (@option Z))) (n : Z),
    TT &&
    emp **
    ((CharArray.mixed_full p n S))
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

Definition mp_arrays_strategy6 :=
  forall (p : Z) (l : (@list Z)) (n : Z),
    TT &&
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
    emp **
    ((UCharArray.mixed_full p n ( some_all l)))
    ).

Definition mp_arrays_strategy7 :=
  forall (p : Z) (l : (@list Z)) (n : Z),
    TT &&
    emp **
    ((UCharArray.mixed_full p n ( some_all l)))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((UCharArray.full p n l))
    ).

Definition mp_arrays_strategy8 :=
  forall (p : Z) (S : (@list (@option Z))) (n : Z),
    TT &&
    emp **
    ((UCharArray.mixed_full p n S))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((UCharArray.undef_full p n))
    ).

Definition mp_arrays_strategy9 :=
  forall (p : Z) (l : (@list Z)) (n : Z),
    TT &&
    emp **
    ((UIntArray.full p n l))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((UIntArray.undef_full p n))
    ).

Definition mp_arrays_strategy10 :=
  forall (n : Z) (p : Z) (q : Z),
    TT &&
    (“ (q = p) ”) &&
    (“ (Z.le 1 n) ”) &&
    emp **
    ((CharArray.undef_full p n))
    |--
    (
    TT &&
    emp **
    ((CharArray.undef_full (Z.add p (Z.mul 1 (@sizeof_front_end_type FET_char))) (Z.sub n 1)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((poly_undef_store FET_char q))
    ).

Definition mp_arrays_strategy11 :=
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

Definition mp_arrays_strategy12 :=
  forall (n1 : Z) (n2 : Z) (p : Z) (q : Z) (l : (@list Z)),
    TT &&
    (“ (q = p) ”) &&
    (“ (n1 = n2) ”) &&
    emp **
    ((CharArray.full p n1 l))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((CharArray.undef_full q n2))
    ).

Definition mp_arrays_strategy13 :=
  forall (n1 : Z) (n2 : Z) (p : Z) (q : Z) (l : (@list Z)),
    TT &&
    (“ (q = p) ”) &&
    (“ (n1 = n2) ”) &&
    emp **
    ((UCharArray.full p n1 l))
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

Module Type mp_arrays_Strategy_Correct.

  Axiom mp_arrays_strategy1_correctness : mp_arrays_strategy1.
  Axiom mp_arrays_strategy2_correctness : mp_arrays_strategy2.
  Axiom mp_arrays_strategy3_correctness : mp_arrays_strategy3.
  Axiom mp_arrays_strategy4_correctness : mp_arrays_strategy4.
  Axiom mp_arrays_strategy5_correctness : mp_arrays_strategy5.
  Axiom mp_arrays_strategy6_correctness : mp_arrays_strategy6.
  Axiom mp_arrays_strategy7_correctness : mp_arrays_strategy7.
  Axiom mp_arrays_strategy8_correctness : mp_arrays_strategy8.
  Axiom mp_arrays_strategy9_correctness : mp_arrays_strategy9.
  Axiom mp_arrays_strategy10_correctness : mp_arrays_strategy10.
  Axiom mp_arrays_strategy11_correctness : mp_arrays_strategy11.
  Axiom mp_arrays_strategy12_correctness : mp_arrays_strategy12.
  Axiom mp_arrays_strategy13_correctness : mp_arrays_strategy13.

End mp_arrays_Strategy_Correct.
