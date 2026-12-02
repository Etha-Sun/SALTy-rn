Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Require Import C04Spec.Model.
Require Import C04Spec.Memory C04Spec.StructsNeon.
Require Import C04Spec.DomainFacts.
Require Import NeonLib.NeonLib C04Join.OutputMemory C04Join.OutputBridge C04Join.OutputWindowsAll.
Require Import C04Lane.OutputLane.
Require Import C04Rvv.CellRead.
Require Import C04Rvv.RowPrefixFacts C04Rvv.OutputSpan VektoRvv.RvvModel.
Require Import C04Rvv.OutputRead.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Definition specmemory_strategy1 :=
  forall (O : OutState) (i : Z) (a : fp32) (base : Z) (W : (@list Z)),
    TT &&
    (“ (output_readable W O base i a) ”) &&
    emp **
    ((out_data W O))
    |--
    (
    TT &&
    (“ (output_readable W O base i a) ”) &&
    emp **
    ((output_read_loan W O (Z.add base (Z.mul i (@sizeof_front_end_type FET_float))) a))
    ) ** (
    ALL (v : fp32),
      TT &&
      (“ (v = a) ”) &&
      emp -*
      TT &&
      emp **
      ((store_float (Z.add base (Z.mul i (@sizeof_front_end_type FET_float))) v))
      ).

Definition specmemory_strategy2 :=
  forall (O : OutState) (W : (@list Z)) (a : fp32) (p : Z),
    TT &&
    emp **
    ((output_read_loan W O p a)) **
    ((store_float p a))
    |--
    (
    TT &&
    emp **
    ((out_data W O))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Module Type specmemory_Strategy_Correct.

  Axiom specmemory_strategy1_correctness : specmemory_strategy1.
  Axiom specmemory_strategy2_correctness : specmemory_strategy2.

End specmemory_Strategy_Correct.
