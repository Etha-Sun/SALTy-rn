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
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Definition memory_strategy1 :=
  forall (p : Z) (F : ROMap),
    TT &&
    (“ (present F p) ”) &&
    emp **
    ((ro_data F))
    |--
    (
    TT &&
    (“ (present F p) ”) &&
    emp **
    ((loan_frame F p 1))
    ) ** (
    ALL (L : (@list fp32)),
      TT &&
      (“ (L = ( snapshot F p 1)) ”) &&
      emp -*
      TT &&
      emp **
      ((FloatArray.full p 1 L))
      ).

Definition memory_strategy3 :=
  forall (input : Z) (weights : Z) (H : Z) (top : Z) (finish : Z) (channels : Z) (start : Z) (N : Z) (params : Z) (zero : Z) (F : ROMap),
    TT &&
    (“ (input_domain F input zero weights params H N top start finish channels) ”) &&
    emp **
    ((ro_data F))
    |--
    (
    TT &&
    (“ (input_domain F input zero weights params H N top start finish channels) ”) &&
    emp **
    ((loan_frame F weights (Z.mul 112 (Z.div (Z.add channels 3) 4))))
    ) ** (
    ALL (L : (@list fp32)),
      TT &&
      (“ (L = ( snapshot F weights (Z.mul 112 (Z.div (Z.add channels 3) 4)))) ”) &&
      emp -*
      TT &&
      emp **
      ((FloatArray.full weights (Z.mul 112 (Z.div (Z.add channels 3) 4)) L))
      ).

Definition memory_strategy4 :=
  forall (input : Z) (weights : Z) (H : Z) (top : Z) (finish : Z) (channels : Z) (start : Z) (N : Z) (params : Z) (zero : Z) (F : ROMap) (row : Z),
    TT &&
    (“ (input_domain F input zero weights params H N top start finish channels) ”) &&
    emp **
    ((ro_data F))
    |--
    (
    TT &&
    (“ (input_domain F input zero weights params H N top start finish channels) ”) &&
    emp **
    ((loan_frame F ( row_base input zero H N row) (Z.add (Z.mul 3 N) 3)))
    ) ** (
    ALL (L : (@list fp32)),
      TT &&
      (“ (L = ( snapshot F ( row_base input zero H N row) (Z.add (Z.mul 3 N) 3))) ”) &&
      emp -*
      TT &&
      emp **
      ((FloatArray.full ( row_base input zero H N row) (Z.add (Z.mul 3 N) 3) L))
      ).

Definition memory_strategy5 :=
  forall (L : (@list fp32)) (F : ROMap) (n : Z) (p : Z) (q : Z) (m : Z),
    TT &&
    (“ (q = p) ”) &&
    (“ (m = n) ”) &&
    (“ (L = ( snapshot F p n)) ”) &&
    emp **
    ((loan_frame F p n)) **
    ((FloatArray.full q m L))
    |--
    (
    TT &&
    emp **
    ((ro_data F))
    ) ** (
    ALL (target : Z) (K : (@list fp32)) (count : Z),
      TT &&
      emp **
      ((FloatArray.full target count K)) -*
      TT &&
      emp **
      ((FloatArray.full target count K))
      ).

Definition memory_strategy6 :=
  forall (p : Z) (L : (@list Z)) (n : Z),
    TT &&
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
    ((UIntArray.undef_full p n))
    ).

Definition memory_strategy7 :=
  forall (n : Z) (W : (@list Z)) (p : Z) (O : OutState),
    TT &&
    (“ (output_window W p n) ”) &&
    (“ (Z.le 2 n) ”) &&
    emp **
    ((out_data W O))
    |--
    (
    TT &&
    (“ (output_window W p n) ”) &&
    emp **
    ((out_loan_two W O p))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((FloatArray.undef_full p 2))
    ).

Definition memory_strategy9 :=
  forall (input : Z) (weights : Z) (H : Z) (top : Z) (finish : Z) (channels : Z) (start : Z) (N : Z) (params : Z) (zero : Z) (F : ROMap) (row : Z),
    TT &&
    (“ (input_domain F input zero weights params H N top start finish channels) ”) &&
    emp **
    ((ro_data F))
    |--
    (
    TT &&
    (“ (input_domain F input zero weights params H N top start finish channels) ”) &&
    emp **
    ((loan_frame F ( row_base input zero H N row) (Z.add (Z.mul 3 N) 3)))
    ) ** (
    ALL (S : (@list (@option fp32))),
      TT &&
      (“ (S = (@some_all fp32 ( snapshot F ( row_base input zero H N row) (Z.add (Z.mul 3 N) 3)))) ”) &&
      emp -*
      TT &&
      emp **
      ((FloatArray.mixed_full ( row_base input zero H N row) (Z.add (Z.mul 3 N) 3) S))
      ).

Definition memory_strategy11 :=
  forall (input : Z) (weights : Z) (H : Z) (top : Z) (finish : Z) (channels : Z) (start : Z) (N : Z) (params : Z) (zero : Z) (F : ROMap),
    TT &&
    (“ (input_domain F input zero weights params H N top start finish channels) ”) &&
    emp **
    ((ro_data F))
    |--
    (
    TT &&
    (“ (input_domain F input zero weights params H N top start finish channels) ”) &&
    emp **
    ((loan_frame F weights (Z.mul 112 (Z.div (Z.add channels 3) 4))))
    ) ** (
    ALL (S : (@list (@option fp32))),
      TT &&
      (“ (S = (@some_all fp32 ( snapshot F weights (Z.mul 112 (Z.div (Z.add channels 3) 4))))) ”) &&
      emp -*
      TT &&
      emp **
      ((FloatArray.mixed_full weights (Z.mul 112 (Z.div (Z.add channels 3) 4)) S))
      ).

Definition memory_strategy12 :=
  forall (n : Z) (W : (@list Z)) (p : Z) (O : OutState),
    TT &&
    (“ (output_window W p n) ”) &&
    (“ (Z.le 1 n) ”) &&
    emp **
    ((out_data W O))
    |--
    (
    TT &&
    (“ (output_window W p n) ”) &&
    emp **
    ((out_loan_one W O p))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((FloatArray.undef_full p 1))
    ).

Definition memory_strategy2 :=
  forall (L : (@list fp32)) (F : ROMap) (n : Z) (p : Z) (q : Z) (m : Z),
    TT &&
    (“ (q = p) ”) &&
    (“ (m = n) ”) &&
    (“ (L = ( snapshot F p n)) ”) &&
    emp **
    ((loan_frame F p n)) **
    ((FloatArray.full q m L))
    |--
    (
    TT &&
    emp **
    ((ro_data F))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition memory_strategy8 :=
  forall (O : OutState) (W : (@list Z)) (p : Z) (V : (@list Z)),
    TT &&
    emp **
    ((out_loan_two W O p)) **
    ((FloatArray.full p 2 ( n_vst1_f32 V)))
    |--
    (
    TT &&
    emp **
    ((out_data W ( put_store_two O p V)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition memory_strategy10 :=
  forall (S : (@list (@option fp32))) (p : Z) (n : Z) (F : ROMap) (q : Z) (m : Z),
    TT &&
    (“ (q = p) ”) &&
    (“ (m = n) ”) &&
    (“ (S = (@some_all fp32 ( snapshot F p n))) ”) &&
    emp **
    ((loan_frame F p n)) **
    ((FloatArray.mixed_full q m S))
    |--
    (
    TT &&
    emp **
    ((ro_data F))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Definition memory_strategy13 :=
  forall (O : OutState) (W : (@list Z)) (p : Z) (imm : Z) (V : (@list Z)),
    TT &&
    emp **
    ((out_loan_one W O p)) **
    ((FloatArray.full p 1 ( n_vst1q_lane_f32 V imm)))
    |--
    (
    TT &&
    emp **
    ((out_data W ( put_store_lane O p V imm)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Module Type memory_Strategy_Correct.

  Axiom memory_strategy1_correctness : memory_strategy1.
  Axiom memory_strategy3_correctness : memory_strategy3.
  Axiom memory_strategy4_correctness : memory_strategy4.
  Axiom memory_strategy5_correctness : memory_strategy5.
  Axiom memory_strategy6_correctness : memory_strategy6.
  Axiom memory_strategy7_correctness : memory_strategy7.
  Axiom memory_strategy9_correctness : memory_strategy9.
  Axiom memory_strategy11_correctness : memory_strategy11.
  Axiom memory_strategy12_correctness : memory_strategy12.
  Axiom memory_strategy2_correctness : memory_strategy2.
  Axiom memory_strategy8_correctness : memory_strategy8.
  Axiom memory_strategy10_correctness : memory_strategy10.
  Axiom memory_strategy13_correctness : memory_strategy13.

End memory_Strategy_Correct.
