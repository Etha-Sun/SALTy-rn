Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Require Import Dwconv.SourceModel Dwconv.ArrayBorrow Dwconv.OutputBorrow.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Definition dw_maps_strategy5 :=
  forall (F : DwROMap),
    TT &&
    emp **
    ((dw_data F))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((dw_data F))
    ).

Definition dw_maps_strategy6 :=
  forall (P : DwPtrMap),
    TT &&
    emp **
    ((dw_ptr_data P))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((dw_ptr_data P))
    ).

Definition dw_maps_strategy7 :=
  forall (p : Z) (q : Z) (v : fp32),
    TT &&
    (“ (p = q) ”) &&
    emp **
    ((store_float p v))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((store_float q v))
    ).

Definition dw_maps_strategy8 :=
  forall (p : Z) (q : Z) (v : Z),
    TT &&
    (“ (p = q) ”) &&
    emp **
    ((poly_store FET_ptr p v))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((poly_store FET_ptr q v))
    ).

Definition dw_maps_strategy11 :=
  forall (p : Z) (L1 : (@list fp32)) (n : Z),
    TT &&
    emp **
    ((FloatArray.full p n L1))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (L2 : (@list fp32)),
      TT &&
      (“ (L1 = L2) ”) &&
      emp -*
      TT &&
      emp **
      ((FloatArray.full p n L2))
      ).

Definition dw_maps_strategy15 :=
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

Definition dw_maps_strategy2 :=
  forall (p : Z) (F : DwROMap) (q : Z),
    TT &&
    (“ (q = p) ”) &&
    (“ (dw_present F p) ”) &&
    emp **
    ((dw_data ( dw_pop F p))) **
    ((store_float q ( dw_get F p)))
    |--
    (
    TT &&
    emp **
    ((dw_data F))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition dw_maps_strategy4 :=
  forall (p : Z) (P : DwPtrMap) (q : Z),
    TT &&
    (“ (q = p) ”) &&
    (“ (dw_ptr_present P p) ”) &&
    emp **
    ((dw_ptr_data ( dw_ptr_pop P p))) **
    ((poly_store FET_ptr q ( dw_ptr_get P p)))
    |--
    (
    TT &&
    emp **
    ((dw_ptr_data P))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition dw_maps_strategy10 :=
  forall (p : Z) (F : DwROMap) (n : Z),
    TT &&
    emp **
    ((dw_ro_loan F p n)) **
    ((FloatArray.full p n ( dw_span F p n)))
    |--
    (
    TT &&
    emp **
    ((dw_data F))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition dw_maps_strategy14 :=
  forall (O : DwOutput) (W : (@list Z)) (p : Z) (L : (@list fp32)) (n : Z),
    TT &&
    emp **
    ((dw_output_loan W O p n)) **
    ((FloatArray.full p n L))
    |--
    (
    TT &&
    emp **
    ((dw_output W ( dw_write_span O p L)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition dw_maps_strategy1 :=
  forall (p : Z) (F : DwROMap),
    TT &&
    (“ (dw_present F p) ”) &&
    emp **
    ((dw_data F))
    |--
    (
    TT &&
    emp **
    ((dw_data ( dw_pop F p))) **
    ((store_float p ( dw_get F p)))
    ) ** (
    ALL (v : fp32),
      TT &&
      emp **
      ((store_float p v)) -*
      TT &&
      emp **
      ((store_float p v))
      ).

Definition dw_maps_strategy3 :=
  forall (p : Z) (P : DwPtrMap),
    TT &&
    (“ (dw_ptr_present P p) ”) &&
    emp **
    ((dw_ptr_data P))
    |--
    (
    TT &&
    emp **
    ((dw_ptr_data ( dw_ptr_pop P p))) **
    ((poly_store FET_ptr p ( dw_ptr_get P p)))
    ) ** (
    ALL (v : Z),
      TT &&
      emp **
      ((poly_store FET_ptr p v)) -*
      TT &&
      emp **
      ((poly_store FET_ptr p v))
      ).

Definition dw_maps_strategy12 :=
  forall (n : Z) (m : Z) (q : Z) (p : Z) (L : (@list Z)),
    TT &&
    (“ (p = q) ”) &&
    (“ (n = m) ”) &&
    emp **
    ((UIntArray.full p n L))
    |--
    (
    TT &&
    emp
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((UIntArray.undef_full q m))
    ).

Definition dw_maps_strategy9 :=
  forall (p : Z) (n : Z) (F : DwROMap),
    TT &&
    (“ (Z.le 0 n) ”) &&
    (“ (dw_window F p n) ”) &&
    emp **
    ((dw_data F))
    |--
    (
    TT &&
    emp **
    ((dw_ro_loan F p n)) **
    ((FloatArray.full p n ( dw_span F p n)))
    ) ** (
    ALL (L : (@list fp32)),
      TT &&
      emp **
      ((FloatArray.full p n L)) -*
      TT &&
      emp **
      ((FloatArray.full p n L))
      ).

Definition dw_maps_strategy13 :=
  forall (p : Z) (n : Z) (W : (@list Z)) (O : DwOutput),
    TT &&
    (“ (Z.le 0 n) ”) &&
    (“ (dw_distinct W) ”) &&
    (“ (dw_write_window W p n) ”) &&
    emp **
    ((dw_output W O))
    |--
    (
    TT &&
    emp **
    ((dw_output_loan W O p n)) **
    ((FloatArray.undef_full p n))
    ) ** (
    TT &&
    emp **
    ((FloatArray.undef_full p n)) -*
    TT &&
    emp **
    ((FloatArray.undef_full p n))
    ).

Module Type dw_maps_Strategy_Correct.

  Axiom dw_maps_strategy5_correctness : dw_maps_strategy5.
  Axiom dw_maps_strategy6_correctness : dw_maps_strategy6.
  Axiom dw_maps_strategy7_correctness : dw_maps_strategy7.
  Axiom dw_maps_strategy8_correctness : dw_maps_strategy8.
  Axiom dw_maps_strategy11_correctness : dw_maps_strategy11.
  Axiom dw_maps_strategy15_correctness : dw_maps_strategy15.
  Axiom dw_maps_strategy2_correctness : dw_maps_strategy2.
  Axiom dw_maps_strategy4_correctness : dw_maps_strategy4.
  Axiom dw_maps_strategy10_correctness : dw_maps_strategy10.
  Axiom dw_maps_strategy14_correctness : dw_maps_strategy14.
  Axiom dw_maps_strategy1_correctness : dw_maps_strategy1.
  Axiom dw_maps_strategy3_correctness : dw_maps_strategy3.
  Axiom dw_maps_strategy12_correctness : dw_maps_strategy12.
  Axiom dw_maps_strategy9_correctness : dw_maps_strategy9.
  Axiom dw_maps_strategy13_correctness : dw_maps_strategy13.

End dw_maps_Strategy_Correct.
