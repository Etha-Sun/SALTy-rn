Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Require Import VcvtLanes.NeonLanes.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Definition vcvt_neon_arrays_strategy12 :=
  forall (n : Z) (b : Z) (p : Z) (a : Z),
    TT &&
    (“ (Z.le 0 n) ”) &&
    emp **
    ((FloatArray.undef_full (Z.add (Z.add p (Z.mul a (@sizeof_front_end_type FET_float))) (Z.mul b (@sizeof_front_end_type FET_float))) n))
    |--
    (
    TT &&
    emp **
    ((FloatArray.undef_full (Z.add p (Z.mul (Z.add a b) (@sizeof_front_end_type FET_float))) n))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition vcvt_neon_arrays_strategy13 :=
  forall (n : Z) (b : Z) (p : Z) (a : Z) (l : (@list fp32)),
    TT &&
    (“ (Z.le 0 n) ”) &&
    emp **
    ((FloatArray.full (Z.add (Z.add p (Z.mul a (@sizeof_front_end_type FET_float))) (Z.mul b (@sizeof_front_end_type FET_float))) n l))
    |--
    (
    TT &&
    emp **
    ((FloatArray.full (Z.add p (Z.mul (Z.add a b) (@sizeof_front_end_type FET_float))) n l))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition vcvt_neon_arrays_strategy1 :=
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

Definition vcvt_neon_arrays_strategy3 :=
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

Definition vcvt_neon_arrays_strategy4 :=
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

Definition vcvt_neon_arrays_strategy6 :=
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

Definition vcvt_neon_arrays_strategy10 :=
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

Definition vcvt_neon_arrays_strategy11 :=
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

Definition vcvt_neon_arrays_strategy2 :=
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

Definition vcvt_neon_arrays_strategy5 :=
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

Definition vcvt_neon_arrays_strategy9 :=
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

Definition vcvt_neon_arrays_strategy7 :=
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

Definition vcvt_neon_arrays_strategy8 :=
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

Module Type vcvt_neon_arrays_Strategy_Correct.

  Axiom vcvt_neon_arrays_strategy12_correctness : vcvt_neon_arrays_strategy12.
  Axiom vcvt_neon_arrays_strategy13_correctness : vcvt_neon_arrays_strategy13.
  Axiom vcvt_neon_arrays_strategy1_correctness : vcvt_neon_arrays_strategy1.
  Axiom vcvt_neon_arrays_strategy3_correctness : vcvt_neon_arrays_strategy3.
  Axiom vcvt_neon_arrays_strategy4_correctness : vcvt_neon_arrays_strategy4.
  Axiom vcvt_neon_arrays_strategy6_correctness : vcvt_neon_arrays_strategy6.
  Axiom vcvt_neon_arrays_strategy10_correctness : vcvt_neon_arrays_strategy10.
  Axiom vcvt_neon_arrays_strategy11_correctness : vcvt_neon_arrays_strategy11.
  Axiom vcvt_neon_arrays_strategy2_correctness : vcvt_neon_arrays_strategy2.
  Axiom vcvt_neon_arrays_strategy5_correctness : vcvt_neon_arrays_strategy5.
  Axiom vcvt_neon_arrays_strategy9_correctness : vcvt_neon_arrays_strategy9.
  Axiom vcvt_neon_arrays_strategy7_correctness : vcvt_neon_arrays_strategy7.
  Axiom vcvt_neon_arrays_strategy8_correctness : vcvt_neon_arrays_strategy8.

End vcvt_neon_arrays_Strategy_Correct.
