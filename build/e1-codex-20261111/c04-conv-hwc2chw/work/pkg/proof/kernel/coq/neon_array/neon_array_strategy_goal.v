Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Require Import NeonLib.NeonLib.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Definition neon_array_strategy1 :=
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

Definition neon_array_strategy2 :=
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
      ((UIntArray.undef_full p n))
      ).

Definition neon_array_strategy3 :=
  forall (p : Z) (l : (@list fp32)) (n : Z),
    TT &&
    emp **
    ((FloatArray.full p n l))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (s : (@list (@option fp32))),
      TT &&
      (“ (s = (@some_all fp32 l)) ”) &&
      emp -*
      TT &&
      emp **
      ((FloatArray.mixed_full p n s))
      ).

Definition neon_array_strategy4 :=
  forall (p : Z) (s : (@list (@option fp32))) (n : Z),
    TT &&
    emp **
    ((FloatArray.mixed_full p n s))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (l : (@list fp32)),
      TT &&
      (“ (s = (@some_all fp32 l)) ”) &&
      emp -*
      TT &&
      emp **
      ((FloatArray.full p n l))
      ).

Definition neon_array_strategy5 :=
  forall (u : Z) (l : (@list fp32)) (m : Z) (p : Z),
    TT &&
    (“ (Z.le 0 u) ”) &&
    emp **
    ((FloatArray.full p m l)) **
    ((FloatArray.undef_full (Z.add p (Z.mul m (@sizeof_front_end_type FET_float))) u))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (n : Z) (s : (@list (@option fp32))),
      TT &&
      (“ (s = (@some_pre fp32 l u)) ”) &&
      (“ (n = (Z.add m u)) ”) &&
      emp -*
      TT &&
      emp **
      ((FloatArray.mixed_full p n s))
      ).

Definition neon_array_strategy6 :=
  forall (u : Z) (p : Z) (s : (@list (@option fp32))) (n : Z),
    TT &&
    (“ (Z.le 0 u) ”) &&
    emp **
    ((FloatArray.mixed_full p n s))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (m : Z) (l : (@list fp32)),
      TT &&
      (“ (s = (@some_pre fp32 l u)) ”) &&
      (“ (n = (Z.add m u)) ”) &&
      emp -*
      TT &&
      emp **
      ((FloatArray.full p m l)) **
      ((FloatArray.undef_full (Z.add p (Z.mul m (@sizeof_front_end_type FET_float))) u))
      ).

Definition neon_array_strategy7 :=
  forall (p : Z) (l : (@list Z)) (n : Z),
    TT &&
    emp **
    ((UIntArray.full p n l))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (s : (@list (@option Z))),
      TT &&
      (“ (s = (@some_all Z l)) ”) &&
      emp -*
      TT &&
      emp **
      ((UIntArray.mixed_full p n s))
      ).

Definition neon_array_strategy8 :=
  forall (p : Z) (s : (@list (@option Z))) (n : Z),
    TT &&
    emp **
    ((UIntArray.mixed_full p n s))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (l : (@list Z)),
      TT &&
      (“ (s = (@some_all Z l)) ”) &&
      emp -*
      TT &&
      emp **
      ((UIntArray.full p n l))
      ).

Definition neon_array_strategy9 :=
  forall (u : Z) (l : (@list Z)) (m : Z) (p : Z),
    TT &&
    (“ (Z.le 0 u) ”) &&
    emp **
    ((UIntArray.full p m l)) **
    ((UIntArray.undef_full (Z.add p (Z.mul m (@sizeof_front_end_type FET_uint))) u))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (n : Z) (s : (@list (@option Z))),
      TT &&
      (“ (s = (@some_pre Z l u)) ”) &&
      (“ (n = (Z.add m u)) ”) &&
      emp -*
      TT &&
      emp **
      ((UIntArray.mixed_full p n s))
      ).

Definition neon_array_strategy10 :=
  forall (u : Z) (p : Z) (s : (@list (@option Z))) (n : Z),
    TT &&
    (“ (Z.le 0 u) ”) &&
    emp **
    ((UIntArray.mixed_full p n s))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (m : Z) (l : (@list Z)),
      TT &&
      (“ (s = (@some_pre Z l u)) ”) &&
      (“ (n = (Z.add m u)) ”) &&
      emp -*
      TT &&
      emp **
      ((UIntArray.full p m l)) **
      ((UIntArray.undef_full (Z.add p (Z.mul m (@sizeof_front_end_type FET_uint))) u))
      ).

Module Type neon_array_Strategy_Correct.

  Axiom neon_array_strategy1_correctness : neon_array_strategy1.
  Axiom neon_array_strategy2_correctness : neon_array_strategy2.
  Axiom neon_array_strategy3_correctness : neon_array_strategy3.
  Axiom neon_array_strategy4_correctness : neon_array_strategy4.
  Axiom neon_array_strategy5_correctness : neon_array_strategy5.
  Axiom neon_array_strategy6_correctness : neon_array_strategy6.
  Axiom neon_array_strategy7_correctness : neon_array_strategy7.
  Axiom neon_array_strategy8_correctness : neon_array_strategy8.
  Axiom neon_array_strategy9_correctness : neon_array_strategy9.
  Axiom neon_array_strategy10_correctness : neon_array_strategy10.

End neon_array_Strategy_Correct.
