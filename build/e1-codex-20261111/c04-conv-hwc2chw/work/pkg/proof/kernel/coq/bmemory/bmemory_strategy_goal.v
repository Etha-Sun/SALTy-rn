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
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Definition bmemory_strategy14 :=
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
    ((b_cell_loan F p))
    ) ** (
    ALL (v : fp32),
      TT &&
      (“ (v = ( get F p)) ”) &&
      emp -*
      TT &&
      emp **
      ((store_float p v))
      ).

Definition bmemory_strategy16 :=
  forall (F : ROMap) (p : Z),
    TT &&
    emp **
    ((b_cell_loan F p)) **
    ((store_float p ( get F p)))
    |--
    (
    TT &&
    emp **
    ((ro_data F))
    ) ** (
    ALL (wanted : fp32) (target : Z),
      TT &&
      emp **
      ((store_float target wanted)) -*
      TT &&
      emp **
      ((store_float target wanted))
      ).

Definition bmemory_strategy20 :=
  forall (O : OutState) (W : (@list Z)) (p : Z) (V : (@list Z)) (n : Z),
    TT &&
    emp **
    ((b_output_loan W O p n)) **
    ((FloatArray.full p n ( rv_vse_f32_list n V)))
    |--
    (
    TT &&
    emp **
    ((out_data W ( b_put_store O p n V)))
    ) ** (
    ALL (target : Z) (count : Z),
      TT &&
      emp **
      ((FloatArray.undef_full target count)) -*
      TT &&
      emp **
      ((FloatArray.undef_full target count))
      ).

Definition bmemory_strategy21 :=
  forall (F : ROMap) (p : Z),
    TT &&
    emp **
    ((b_cell_loan F p)) **
    ((store_float p ( get F p)))
    |--
    (
    TT &&
    emp **
    ((ro_data F))
    ) ** (
    ALL (target : Z) (values : (@list fp32)) (count : Z),
      TT &&
      emp **
      ((FloatArray.full target count values)) -*
      TT &&
      emp **
      ((FloatArray.full target count values))
      ).

Definition bmemory_strategy22 :=
  forall (p : Z) (F : ROMap) (n : Z),
    TT &&
    emp **
    ((loan_frame F p n)) **
    ((FloatArray.full p n ( snapshot F p n)))
    |--
    (
    TT &&
    emp **
    ((ro_data F))
    ) ** (
    ALL (wanted : fp32) (target : Z),
      TT &&
      emp **
      ((store_float target wanted)) -*
      TT &&
      emp **
      ((store_float target wanted))
      ).

Definition bmemory_strategy23 :=
  forall (i : Z) (n : Z) (b : Z) (F : ROMap),
    TT &&
    (“ (window F b n) ”) &&
    (“ (Z.le 0 i) ”) &&
    (“ (Z.lt i n) ”) &&
    emp **
    ((ro_data F))
    |--
    (
    TT &&
    (“ (window F b n) ”) &&
    emp **
    ((b_cell_loan F (Z.add b (Z.mul i (@sizeof_front_end_type FET_float)))))
    ) ** (
    ALL (v : fp32),
      TT &&
      (“ (v = ( get F (Z.add b (Z.mul i (@sizeof_front_end_type FET_float))))) ”) &&
      emp -*
      TT &&
      emp **
      ((store_float (Z.add b (Z.mul i (@sizeof_front_end_type FET_float))) v))
      ).

Definition bmemory_strategy1 :=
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

Definition bmemory_strategy3 :=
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

Definition bmemory_strategy4 :=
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

Definition bmemory_strategy5 :=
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

Definition bmemory_strategy6 :=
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

Definition bmemory_strategy7 :=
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

Definition bmemory_strategy9 :=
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

Definition bmemory_strategy11 :=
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

Definition bmemory_strategy12 :=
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

Definition bmemory_strategy17 :=
  forall (input : Z) (H : Z) (N : Z) (zero : Z) (F : ROMap) (params : Z) (start : Z) (channels : Z) (finish : Z) (top : Z) (weights : Z) (row : Z),
    TT &&
    (“ (input_domain F input zero weights params H N top start finish channels) ”) &&
    (“ (b_prefix_domain F input zero H N) ”) &&
    emp **
    ((ro_data F))
    |--
    (
    TT &&
    (“ (input_domain F input zero weights params H N top start finish channels) ”) &&
    (“ (b_prefix_domain F input zero H N) ”) &&
    emp **
    ((loan_frame F (Z.sub ( row_base input zero H N row) 12) (Z.add (Z.mul 3 N) 6)))
    ) ** (
    ALL (L : (@list fp32)),
      TT &&
      (“ (L = ( snapshot F (Z.sub ( row_base input zero H N row) 12) (Z.add (Z.mul 3 N) 6))) ”) &&
      emp -*
      TT &&
      emp **
      ((FloatArray.full (Z.sub ( row_base input zero H N row) 12) (Z.add (Z.mul 3 N) 6) L))
      ).

Definition bmemory_strategy18 :=
  forall (count : Z) (remaining : Z) (p : Z) (W : (@list Z)) (O : OutState),
    TT &&
    (“ (output_window W p remaining) ”) &&
    (“ (Z.le 0 count) ”) &&
    (“ (Z.le count remaining) ”) &&
    emp **
    ((out_data W O))
    |--
    (
    TT &&
    (“ (output_window W p remaining) ”) &&
    emp **
    ((b_output_loan W O p count))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp **
    ((FloatArray.undef_full p count))
    ).

Definition bmemory_strategy2 :=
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

Definition bmemory_strategy8 :=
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

Definition bmemory_strategy10 :=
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

Definition bmemory_strategy13 :=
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

Definition bmemory_strategy15 :=
  forall (F : ROMap) (p : Z),
    TT &&
    emp **
    ((b_cell_loan F p)) **
    ((store_float p ( get F p)))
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

Definition bmemory_strategy19 :=
  forall (O : OutState) (W : (@list Z)) (p : Z) (V : (@list Z)) (n : Z),
    TT &&
    emp **
    ((b_output_loan W O p n)) **
    ((FloatArray.full p n ( rv_vse_f32_list n V)))
    |--
    (
    TT &&
    emp **
    ((out_data W ( b_put_store O p n V)))
    ) ** (
    TT &&
    emp -*
    TT &&
    emp
    ).

Module Type bmemory_Strategy_Correct.

  Axiom bmemory_strategy14_correctness : bmemory_strategy14.
  Axiom bmemory_strategy16_correctness : bmemory_strategy16.
  Axiom bmemory_strategy20_correctness : bmemory_strategy20.
  Axiom bmemory_strategy21_correctness : bmemory_strategy21.
  Axiom bmemory_strategy22_correctness : bmemory_strategy22.
  Axiom bmemory_strategy23_correctness : bmemory_strategy23.
  Axiom bmemory_strategy1_correctness : bmemory_strategy1.
  Axiom bmemory_strategy3_correctness : bmemory_strategy3.
  Axiom bmemory_strategy4_correctness : bmemory_strategy4.
  Axiom bmemory_strategy5_correctness : bmemory_strategy5.
  Axiom bmemory_strategy6_correctness : bmemory_strategy6.
  Axiom bmemory_strategy7_correctness : bmemory_strategy7.
  Axiom bmemory_strategy9_correctness : bmemory_strategy9.
  Axiom bmemory_strategy11_correctness : bmemory_strategy11.
  Axiom bmemory_strategy12_correctness : bmemory_strategy12.
  Axiom bmemory_strategy17_correctness : bmemory_strategy17.
  Axiom bmemory_strategy18_correctness : bmemory_strategy18.
  Axiom bmemory_strategy2_correctness : bmemory_strategy2.
  Axiom bmemory_strategy8_correctness : bmemory_strategy8.
  Axiom bmemory_strategy10_correctness : bmemory_strategy10.
  Axiom bmemory_strategy13_correctness : bmemory_strategy13.
  Axiom bmemory_strategy15_correctness : bmemory_strategy15.
  Axiom bmemory_strategy19_correctness : bmemory_strategy19.

End bmemory_Strategy_Correct.
