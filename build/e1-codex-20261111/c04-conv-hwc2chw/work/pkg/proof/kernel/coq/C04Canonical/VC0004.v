Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Reals.Reals.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope R_scope.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import NeonLib.NeonLib.
Require Import C04Spec.Model.
Require Import C04Spec.Memory C04Spec.StructsNeon.
Require Import C04Spec.DomainFacts.
Require Import C04Join.JoinModel C04Join.OutputMemory C04Join.OutputWindows C04Join.OutputBridge C04Join.OutputWindowsAll.
Require Import C04Width.WidthModel.
Require Import C04Lane.OutputLane.
Require Import C04Loop.RowLoop.
Require Import C04Merge.MergeWidth.
Require Import C04Merge.MergeTail.
Local Open Scope sac.
From memory Require Import memory_strategy_goal.
From memory Require Import memory_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.

From C04Actual Require Import AddressFacts ControlFacts ResourceTactics ArithmeticTactics ResourceFlow ChannelFacts ChannelCompleteMask ChannelCompleteFacts WidthNumberFacts RowBaseFacts ModularTactics.
From C04Next Require Import ChannelAdvance.
From C04Actual Require Import WidthReadFacts.
From C04Tile Require Import TailRawModel TailRawShort TailProgress TailPhysicalStores WidthPhysicalStores WidthObservedOpaque DuplicateRead ClampObservation.
Local Opaque nl_fma nl_fmin nl_fmax step_A order_A  n_vld1q_f32_mix_rel n_vfmaq_laneq_f32_rel.
Definition test_neon_entail_wit_23_1 := 
forall (params_pre: Z) (output_channel_stride_pre: Z) (output_height_stride_pre: Z) (output_channels_pre: Z) (input_padding_top_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (output_y_end_pre: Z) (output_y_start_pre: Z) (input_width_pre: Z) (input_height_pre: Z) (Hi: fp32) (Lo: fp32) (Params: Z) (Cs: Z) (Hs: Z) (Cn: Z) (Top: Z) (Output: Z) (Weights: Z) (Zero: Z) (Input: Z) (End: Z) (Start: Z) (N: Z) (H: Z) (W: (@list Z)) (O: OutState) (F: ROMap) (Y: Z) (B: Z) (K: Z) (O0: OutState) (OC: OutState) (t131: (@list Z)) (t132: (@list Z)) (t104: (@list Z)) (t105: (@list Z)) (t1: (@list Z)) (t2: (@list Z)) (t3: (@list Z)) (t4: (@list Z)) (t5: (@list Z)) (t6: (@list Z)) (t11: (@list Z)) (t16: (@list Z)) (t21: (@list Z)) (t22: (@list Z)) (t23: (@list Z)) (t24: (@list Z)) (t25: (@list Z)) (t26: (@list Z)) (t31: (@list Z)) (t36: (@list Z)) (t41: (@list Z)) (t46: (@list Z)) (t51: (@list Z)) (t56: (@list Z)) (t61: (@list Z)) (t66: (@list Z)) (t71: (@list Z)) (t76: (@list Z)) (t81: (@list Z)) (t86: (@list Z)) (t87: (@list Z)) (t88: (@list Z)) (t89: (@list Z)) (t90: (@list Z)) (t91: (@list Z)) (t96: (@list Z)) (t101: (@list Z)) (iw: Z) (c: Z) (w: Z) (input_y2: Z) (input_y4: Z) (input_height_stride: Z) (input_width_increment: Z) (output_width: Z) (output_channel_increment: Z) (output0: Z) (output1: Z) (i0: Z) (i1: Z) (i2: Z) (i3: Z) (i4: Z) (o0c0: Z) (o0c1: Z) (o0c2: Z) (o0c3: Z) (o1c0: Z) (o1c1: Z) (o1c2: Z) (o1c3: Z) (retval: Z) (PreH1 : (retval = (c_doz (c) (4)))) (PreH2 : (iw = 3)) (PreH3 : (input_height_pre = H)) (PreH4 : (input_width_pre = N)) (PreH5 : (output_y_start_pre = Start)) (PreH6 : (output_y_end_pre = End)) (PreH7 : (input_pre = Input)) (PreH8 : (zero_pre = Zero)) (PreH9 : (weights_pre = Weights)) (PreH10 : (output_pre = Output)) (PreH11 : (input_padding_top_pre = Top)) (PreH12 : (output_channels_pre = Cn)) (PreH13 : (output_height_stride_pre = Hs)) (PreH14 : (output_channel_stride_pre = Cs)) (PreH15 : (params_pre = Params)) (PreH16 : (input_domain F Input Zero Weights Params H N Top Start End Cn )) (PreH17 : (output_layout Output Hs Cs H N Cn End )) (PreH18 : (output_owned W Output Hs Cs Cn Start End ((N + 1 ) ÷ 2 ) )) (PreH19 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH20 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH21 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 (Lo)))) (PreH22 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 (Hi)))) (PreH23 : (0 < H)) (PreH24 : (0 < N)) (PreH25 : (0 < Cn)) (PreH26 : (0 <= Top)) (PreH27 : (Top <= 1)) (PreH28 : (0 <= Start)) (PreH29 : (Start < End)) (PreH30 : (0 <= K)) (PreH31 : (K <= N)) (PreH32 : ((K % ( 4 ) ) = 0)) (PreH33 : (iw = (N - K ))) (PreH34 : (0 <= iw)) (PreH35 : (iw < 4)) (PreH36 : (0 <= B)) (PreH37 : ((4 * B ) < Cn)) (PreH38 : (c = (Cn - (4 * B ) ))) (PreH39 : (w = (Weights + (448 * B ) ))) (PreH40 : (Start <= Y)) (PreH41 : (Y < End)) (PreH42 : (((Y - Start ) % ( 2 ) ) = 0)) (PreH43 : (input_y2 = (((2 * Y ) + 2 ) - Top ))) (PreH44 : (input_y4 = (((2 * Y ) + 4 ) - Top ))) (PreH45 : (input_height_stride = (12 * N ))) (PreH46 : (input_width_increment = (c04_u64 ((12 * (c_round_down (N) (4)) ))))) (PreH47 : (output_width = ((N + 1 ) ÷ 2 ))) (PreH48 : (output_channel_increment = (c04_u64 (((4 * Cs ) - (4 * ((N + 1 ) ÷ 2 ) ) ))))) (PreH49 : (output0 = (Output + (Hs * Y ) ))) (PreH50 : (output1 = (c04_output1 (Output) (Hs) (Y) (End)))) (PreH51 : (i0 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 0 ))) + (12 * K ) ))) (PreH52 : (i1 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 1 ))) + (12 * K ) ))) (PreH53 : (i2 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 2 ))) + (12 * K ) ))) (PreH54 : (i3 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 3 ))) + (12 * K ) ))) (PreH55 : (i4 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 4 ))) + (12 * K ) ))) (PreH56 : (o0c0 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (0)) + (2 * K ) ))) (PreH57 : (output_window W o0c0 ((iw + 1 ) ÷ 2 ) )) (PreH58 : (o0c1 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (1)) + (2 * K ) ))) (PreH59 : (output_window W o0c1 ((iw + 1 ) ÷ 2 ) )) (PreH60 : (o0c2 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (2)) + (2 * K ) ))) (PreH61 : (output_window W o0c2 ((iw + 1 ) ÷ 2 ) )) (PreH62 : (o0c3 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (3)) + (2 * K ) ))) (PreH63 : (output_window W o0c3 ((iw + 1 ) ÷ 2 ) )) (PreH64 : (o1c0 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (0)) + (2 * K ) ))) (PreH65 : (output_window W o1c0 ((iw + 1 ) ÷ 2 ) )) (PreH66 : (o1c1 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (1)) + (2 * K ) ))) (PreH67 : (output_window W o1c1 ((iw + 1 ) ÷ 2 ) )) (PreH68 : (o1c2 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (2)) + (2 * K ) ))) (PreH69 : (output_window W o1c2 ((iw + 1 ) ÷ 2 ) )) (PreH70 : (o1c3 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (3)) + (2 * K ) ))) (PreH71 : (output_window W o1c3 ((iw + 1 ) ÷ 2 ) )) (PreH72 : (iw <= (2 * ((iw + 1 ) ÷ 2 ) ))) (PreH73 : (c04_progress F O O0 Input Zero Weights Output H N Top Cn Hs Cs Start End Y (4 * B ) Lo Hi )) (PreH74 : (prefix_frame O O0 Output Hs Cs Cn Start End Y (4 * B ) ((N + 1 ) ÷ 2 ) )) (PreH75 : (width_progress F O0 OC Input Zero Weights Output H N Top Cn Hs Cs End Y B K (bits32 (Lo)) (bits32 (Hi)) )) (PreH76 : (1 <= iw)) (PreH77 : (iw <= 3)) (PreH78 : (merge_tail_6 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 )) ,
  (out_data W (put_store_two ((put_store_two ((put_store_two ((put_store_two ((put_store_two ((put_store_two ((put_store_two ((put_store_two (OC) (o1c0) ((n_vget_low_f32 ((n_vzip1q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (t132) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (t105) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (o1c1) ((n_vget_high_f32 ((n_vzip1q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (t132) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (t105) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (o1c2) ((n_vget_low_f32 ((n_vzip2q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (t132) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (t105) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (o1c3) ((n_vget_high_f32 ((n_vzip2q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (t132) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (t105) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (o0c0) ((n_vget_low_f32 ((n_vzip1q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (t131) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (t104) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (o0c1) ((n_vget_high_f32 ((n_vzip1q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (t131) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (t104) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (o0c2) ((n_vget_low_f32 ((n_vzip2q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (t131) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (t104) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (o0c3) ((n_vget_high_f32 ((n_vzip2q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (t131) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (t104) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1)))))))))))))) )
  **  (FloatArray.undef_full (o0c3 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o0c2 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o0c1 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o0c0 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o1c3 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o1c2 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o1c1 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o1c0 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1)))))) )
  **  (UIntArray.full &(( &( "vmin" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1)))))) )
  **  (ro_data F )
|--
  (EX (OC_2: OutState)  (B_2: Z) ,
  “ (input_height_pre = H) ” 
  &&  “ (input_width_pre = N) ” 
  &&  “ (output_y_start_pre = Start) ” 
  &&  “ (output_y_end_pre = End) ” 
  &&  “ (input_pre = Input) ” 
  &&  “ (zero_pre = Zero) ” 
  &&  “ (weights_pre = Weights) ” 
  &&  “ (output_pre = Output) ” 
  &&  “ (input_padding_top_pre = Top) ” 
  &&  “ (output_channels_pre = Cn) ” 
  &&  “ (output_height_stride_pre = Hs) ” 
  &&  “ (output_channel_stride_pre = Cs) ” 
  &&  “ (params_pre = Params) ” 
  &&  “ (input_domain F Input Zero Weights Params H N Top Start End Cn ) ” 
  &&  “ (output_layout Output Hs Cs H N Cn End ) ” 
  &&  “ (output_owned W Output Hs Cs Cn Start End ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 (Lo))) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 (Hi))) ” 
  &&  “ (0 < H) ” 
  &&  “ (0 < N) ” 
  &&  “ (0 < Cn) ” 
  &&  “ (0 <= Top) ” 
  &&  “ (Top <= 1) ” 
  &&  “ (0 <= Start) ” 
  &&  “ (Start < End) ” 
  &&  “ (input_height_stride = (12 * N )) ” 
  &&  “ (input_width_increment = (c04_u64 ((12 * (c_round_down (N) (4)) )))) ” 
  &&  “ (output_width = ((N + 1 ) ÷ 2 )) ” 
  &&  “ (output_channel_increment = (c04_u64 (((4 * Cs ) - (4 * ((N + 1 ) ÷ 2 ) ) )))) ” 
  &&  “ (Start <= Y) ” 
  &&  “ (Y < End) ” 
  &&  “ (((Y - Start ) % ( 2 ) ) = 0) ” 
  &&  “ (input_y2 = (((2 * Y ) + 2 ) - Top )) ” 
  &&  “ (input_y4 = (((2 * Y ) + 4 ) - Top )) ” 
  &&  “ (output0 = (Output + (Hs * Y ) )) ” 
  &&  “ (output1 = (c04_output1 (Output) (Hs) (Y) (End))) ” 
  &&  “ (1 <= B_2) ” 
  &&  “ ((4 * (B_2 - 1 ) ) < Cn) ” 
  &&  “ ((4 * B_2 ) <= (Cn + 3 )) ” 
  &&  “ (retval = (c_doz (Cn) ((4 * B_2 )))) ” 
  &&  “ ((w + (112 * sizeof(FLOAT))) = (Weights + (448 * B_2 ) )) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (i0) (64)) - input_width_increment )) (64)) = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 0 )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (i1) (64)) - input_width_increment )) (64)) = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 1 )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (i2) (64)) - input_width_increment )) (64)) = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 2 )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (i3) (64)) - input_width_increment )) (64)) = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 3 )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (i4) (64)) - input_width_increment )) (64)) = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 4 )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o0c0 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((Output + (Hs * Y ) ) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (0)) + (4 * Cs ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o0c1 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((Output + (Hs * Y ) ) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (1)) + (4 * Cs ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o0c2 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((Output + (Hs * Y ) ) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (2)) + (4 * Cs ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o0c3 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((Output + (Hs * Y ) ) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (3)) + (4 * Cs ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o1c0 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (0)) + (4 * Cs ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o1c1 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (1)) + (4 * Cs ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o1c2 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (2)) + (4 * Cs ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o1c3 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (3)) + (4 * Cs ) )))) ” 
  &&  “ (c04_progress F O OC_2 Input Zero Weights Output H N Top Cn Hs Cs Start End Y (4 * B_2 ) Lo Hi ) ” 
  &&  “ (prefix_frame O OC_2 Output Hs Cs Cn Start End Y (4 * B_2 ) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (retval = (c_doz (c) (4))) ” 
  &&  “ (iw = 3) ” 
  &&  “ (input_height_pre = H) ” 
  &&  “ (input_width_pre = N) ” 
  &&  “ (output_y_start_pre = Start) ” 
  &&  “ (output_y_end_pre = End) ” 
  &&  “ (input_pre = Input) ” 
  &&  “ (zero_pre = Zero) ” 
  &&  “ (weights_pre = Weights) ” 
  &&  “ (output_pre = Output) ” 
  &&  “ (input_padding_top_pre = Top) ” 
  &&  “ (output_channels_pre = Cn) ” 
  &&  “ (output_height_stride_pre = Hs) ” 
  &&  “ (output_channel_stride_pre = Cs) ” 
  &&  “ (params_pre = Params) ” 
  &&  “ (input_domain F Input Zero Weights Params H N Top Start End Cn ) ” 
  &&  “ (output_layout Output Hs Cs H N Cn End ) ” 
  &&  “ (output_owned W Output Hs Cs Cn Start End ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 (Lo))) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 (Hi))) ” 
  &&  “ (0 < H) ” 
  &&  “ (0 < N) ” 
  &&  “ (0 < Cn) ” 
  &&  “ (0 <= Top) ” 
  &&  “ (Top <= 1) ” 
  &&  “ (0 <= Start) ” 
  &&  “ (Start < End) ” 
  &&  “ (0 <= K) ” 
  &&  “ (K <= N) ” 
  &&  “ ((K % ( 4 ) ) = 0) ” 
  &&  “ (iw = (N - K )) ” 
  &&  “ (0 <= iw) ” 
  &&  “ (iw < 4) ” 
  &&  “ (0 <= B) ” 
  &&  “ ((4 * B ) < Cn) ” 
  &&  “ (c = (Cn - (4 * B ) )) ” 
  &&  “ (w = (Weights + (448 * B ) )) ” 
  &&  “ (Start <= Y) ” 
  &&  “ (Y < End) ” 
  &&  “ (((Y - Start ) % ( 2 ) ) = 0) ” 
  &&  “ (input_y2 = (((2 * Y ) + 2 ) - Top )) ” 
  &&  “ (input_y4 = (((2 * Y ) + 4 ) - Top )) ” 
  &&  “ (input_height_stride = (12 * N )) ” 
  &&  “ (input_width_increment = (c04_u64 ((12 * (c_round_down (N) (4)) )))) ” 
  &&  “ (output_width = ((N + 1 ) ÷ 2 )) ” 
  &&  “ (output_channel_increment = (c04_u64 (((4 * Cs ) - (4 * ((N + 1 ) ÷ 2 ) ) )))) ” 
  &&  “ (output0 = (Output + (Hs * Y ) )) ” 
  &&  “ (output1 = (c04_output1 (Output) (Hs) (Y) (End))) ” 
  &&  “ (i0 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 0 ))) + (12 * K ) )) ” 
  &&  “ (i1 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 1 ))) + (12 * K ) )) ” 
  &&  “ (i2 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 2 ))) + (12 * K ) )) ” 
  &&  “ (i3 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 3 ))) + (12 * K ) )) ” 
  &&  “ (i4 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 4 ))) + (12 * K ) )) ” 
  &&  “ (o0c0 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (0)) + (2 * K ) )) ” 
  &&  “ (output_window W o0c0 ((iw + 1 ) ÷ 2 ) ) ” 
  &&  “ (o0c1 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (1)) + (2 * K ) )) ” 
  &&  “ (output_window W o0c1 ((iw + 1 ) ÷ 2 ) ) ” 
  &&  “ (o0c2 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (2)) + (2 * K ) )) ” 
  &&  “ (output_window W o0c2 ((iw + 1 ) ÷ 2 ) ) ” 
  &&  “ (o0c3 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (3)) + (2 * K ) )) ” 
  &&  “ (output_window W o0c3 ((iw + 1 ) ÷ 2 ) ) ” 
  &&  “ (o1c0 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (0)) + (2 * K ) )) ” 
  &&  “ (output_window W o1c0 ((iw + 1 ) ÷ 2 ) ) ” 
  &&  “ (o1c1 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (1)) + (2 * K ) )) ” 
  &&  “ (output_window W o1c1 ((iw + 1 ) ÷ 2 ) ) ” 
  &&  “ (o1c2 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (2)) + (2 * K ) )) ” 
  &&  “ (output_window W o1c2 ((iw + 1 ) ÷ 2 ) ) ” 
  &&  “ (o1c3 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (3)) + (2 * K ) )) ” 
  &&  “ (output_window W o1c3 ((iw + 1 ) ÷ 2 ) ) ” 
  &&  “ (iw <= (2 * ((iw + 1 ) ÷ 2 ) )) ” 
  &&  “ (c04_progress F O O0 Input Zero Weights Output H N Top Cn Hs Cs Start End Y (4 * B ) Lo Hi ) ” 
  &&  “ (prefix_frame O O0 Output Hs Cs Cn Start End Y (4 * B ) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (width_progress F O0 OC Input Zero Weights Output H N Top Cn Hs Cs End Y B K (bits32 (Lo)) (bits32 (Hi)) ) ” 
  &&  “ (1 <= iw) ” 
  &&  “ (iw <= 3) ” 
  &&  “ (merge_tail_6 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 ) ”
  &&  (ro_data F )
  **  (out_data W OC_2 )
  **  (UIntArray.full &(( &( "vmin" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1)))))) )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1)))))) )
  **  (FloatArray.undef_full (o0c3 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o0c2 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o0c1 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o0c0 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o1c3 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o1c2 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o1c1 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o1c0 + (2 * sizeof(FLOAT))) (2 - 2 ) ))
  ||
  (EX (OC_5: OutState)  (B_5: Z)  (Y_2: Z)  (B_4: Z)  (K_2: Z)  (O0_2: OutState)  (OC_4: OutState)  (iw_2: Z)  (c_2: Z)  (w_2: Z)  (input_y2_2: Z)  (input_y4_2: Z)  (input_height_stride_2: Z)  (input_width_increment_2: Z)  (output_width_2: Z)  (output_channel_increment_2: Z)  (output0_2: Z)  (output1_2: Z)  (i0_2: Z)  (i1_2: Z)  (i2_2: Z)  (i3_2: Z)  (i4_2: Z)  (o0c0_2: Z)  (o0c1_2: Z)  (o0c2_2: Z)  (o0c3_2: Z)  (o1c0_2: Z)  (o1c1_2: Z)  (o1c2_2: Z)  (o1c3_2: Z)  (retval_3: Z) ,
  “ (input_height_pre = H) ” 
  &&  “ (input_width_pre = N) ” 
  &&  “ (output_y_start_pre = Start) ” 
  &&  “ (output_y_end_pre = End) ” 
  &&  “ (input_pre = Input) ” 
  &&  “ (zero_pre = Zero) ” 
  &&  “ (weights_pre = Weights) ” 
  &&  “ (output_pre = Output) ” 
  &&  “ (input_padding_top_pre = Top) ” 
  &&  “ (output_channels_pre = Cn) ” 
  &&  “ (output_height_stride_pre = Hs) ” 
  &&  “ (output_channel_stride_pre = Cs) ” 
  &&  “ (params_pre = Params) ” 
  &&  “ (input_domain F Input Zero Weights Params H N Top Start End Cn ) ” 
  &&  “ (output_layout Output Hs Cs H N Cn End ) ” 
  &&  “ (output_owned W Output Hs Cs Cn Start End ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 (Lo))) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 (Hi))) ” 
  &&  “ (0 < H) ” 
  &&  “ (0 < N) ” 
  &&  “ (0 < Cn) ” 
  &&  “ (0 <= Top) ” 
  &&  “ (Top <= 1) ” 
  &&  “ (0 <= Start) ” 
  &&  “ (Start < End) ” 
  &&  “ (input_height_stride = (12 * N )) ” 
  &&  “ (input_width_increment = (c04_u64 ((12 * (c_round_down (N) (4)) )))) ” 
  &&  “ (output_width = ((N + 1 ) ÷ 2 )) ” 
  &&  “ (output_channel_increment = (c04_u64 (((4 * Cs ) - (4 * ((N + 1 ) ÷ 2 ) ) )))) ” 
  &&  “ (Start <= Y) ” 
  &&  “ (Y < End) ” 
  &&  “ (((Y - Start ) % ( 2 ) ) = 0) ” 
  &&  “ (input_y2 = (((2 * Y ) + 2 ) - Top )) ” 
  &&  “ (input_y4 = (((2 * Y ) + 4 ) - Top )) ” 
  &&  “ (output0 = (Output + (Hs * Y ) )) ” 
  &&  “ (output1 = (c04_output1 (Output) (Hs) (Y) (End))) ” 
  &&  “ (1 <= B_5) ” 
  &&  “ ((4 * (B_5 - 1 ) ) < Cn) ” 
  &&  “ ((4 * B_5 ) <= (Cn + 3 )) ” 
  &&  “ (retval = (c_doz (Cn) ((4 * B_5 )))) ” 
  &&  “ ((w + (112 * sizeof(FLOAT))) = (Weights + (448 * B_5 ) )) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (i0) (64)) - input_width_increment )) (64)) = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 0 )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (i1) (64)) - input_width_increment )) (64)) = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 1 )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (i2) (64)) - input_width_increment )) (64)) = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 2 )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (i3) (64)) - input_width_increment )) (64)) = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 3 )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (i4) (64)) - input_width_increment )) (64)) = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 4 )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o0c0 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((Output + (Hs * Y ) ) + ((4 * (B_5 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_5 - 1 ) ) )) (0)) + (4 * Cs ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o0c1 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((Output + (Hs * Y ) ) + ((4 * (B_5 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_5 - 1 ) ) )) (1)) + (4 * Cs ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o0c2 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((Output + (Hs * Y ) ) + ((4 * (B_5 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_5 - 1 ) ) )) (2)) + (4 * Cs ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o0c3 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((Output + (Hs * Y ) ) + ((4 * (B_5 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_5 - 1 ) ) )) (3)) + (4 * Cs ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o1c0 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * (B_5 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_5 - 1 ) ) )) (0)) + (4 * Cs ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o1c1 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * (B_5 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_5 - 1 ) ) )) (1)) + (4 * Cs ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o1c2 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * (B_5 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_5 - 1 ) ) )) (2)) + (4 * Cs ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((o1c3 + (2 * sizeof(FLOAT)))) (64)) + output_channel_increment )) (64)) = (c04_u64 (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * (B_5 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_5 - 1 ) ) )) (3)) + (4 * Cs ) )))) ” 
  &&  “ (c04_progress F O OC_5 Input Zero Weights Output H N Top Cn Hs Cs Start End Y (4 * B_5 ) Lo Hi ) ” 
  &&  “ (prefix_frame O OC_5 Output Hs Cs Cn Start End Y (4 * B_5 ) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (retval_3 = (c_doz (c_2) (4))) ” 
  &&  “ (iw_2 = 0) ” 
  &&  “ (input_height_pre = H) ” 
  &&  “ (input_width_pre = N) ” 
  &&  “ (output_y_start_pre = Start) ” 
  &&  “ (output_y_end_pre = End) ” 
  &&  “ (input_pre = Input) ” 
  &&  “ (zero_pre = Zero) ” 
  &&  “ (weights_pre = Weights) ” 
  &&  “ (output_pre = Output) ” 
  &&  “ (input_padding_top_pre = Top) ” 
  &&  “ (output_channels_pre = Cn) ” 
  &&  “ (output_height_stride_pre = Hs) ” 
  &&  “ (output_channel_stride_pre = Cs) ” 
  &&  “ (params_pre = Params) ” 
  &&  “ (input_domain F Input Zero Weights Params H N Top Start End Cn ) ” 
  &&  “ (output_layout Output Hs Cs H N Cn End ) ” 
  &&  “ (output_owned W Output Hs Cs Cn Start End ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 (Lo))) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 (Hi))) ” 
  &&  “ (0 < H) ” 
  &&  “ (0 < N) ” 
  &&  “ (0 < Cn) ” 
  &&  “ (0 <= Top) ” 
  &&  “ (Top <= 1) ” 
  &&  “ (0 <= Start) ” 
  &&  “ (Start < End) ” 
  &&  “ (0 <= K_2) ” 
  &&  “ (K_2 <= N) ” 
  &&  “ ((K_2 % ( 4 ) ) = 0) ” 
  &&  “ (iw_2 = (N - K_2 )) ” 
  &&  “ (0 <= iw_2) ” 
  &&  “ (iw_2 < 4) ” 
  &&  “ (0 <= B_4) ” 
  &&  “ ((4 * B_4 ) < Cn) ” 
  &&  “ (c_2 = (Cn - (4 * B_4 ) )) ” 
  &&  “ (w_2 = (Weights + (448 * B_4 ) )) ” 
  &&  “ (Start <= Y_2) ” 
  &&  “ (Y_2 < End) ” 
  &&  “ (((Y_2 - Start ) % ( 2 ) ) = 0) ” 
  &&  “ (input_y2_2 = (((2 * Y_2 ) + 2 ) - Top )) ” 
  &&  “ (input_y4_2 = (((2 * Y_2 ) + 4 ) - Top )) ” 
  &&  “ (input_height_stride_2 = (12 * N )) ” 
  &&  “ (input_width_increment_2 = (c04_u64 ((12 * (c_round_down (N) (4)) )))) ” 
  &&  “ (output_width_2 = ((N + 1 ) ÷ 2 )) ” 
  &&  “ (output_channel_increment_2 = (c04_u64 (((4 * Cs ) - (4 * ((N + 1 ) ÷ 2 ) ) )))) ” 
  &&  “ (output0_2 = (Output + (Hs * Y_2 ) )) ” 
  &&  “ (output1_2 = (c04_output1 (Output) (Hs) (Y_2) (End))) ” 
  &&  “ (i0_2 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y_2 ) - Top ) + 0 ))) + (12 * K_2 ) )) ” 
  &&  “ (i1_2 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y_2 ) - Top ) + 1 ))) + (12 * K_2 ) )) ” 
  &&  “ (i2_2 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y_2 ) - Top ) + 2 ))) + (12 * K_2 ) )) ” 
  &&  “ (i3_2 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y_2 ) - Top ) + 3 ))) + (12 * K_2 ) )) ” 
  &&  “ (i4_2 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y_2 ) - Top ) + 4 ))) + (12 * K_2 ) )) ” 
  &&  “ (o0c0_2 = ((c04_channel (((Output + (Hs * Y_2 ) ) + ((4 * B_4 ) * Cs ) )) (Cs) ((Cn - (4 * B_4 ) )) (0)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W o0c0_2 ((iw_2 + 1 ) ÷ 2 ) ) ” 
  &&  “ (o0c1_2 = ((c04_channel (((Output + (Hs * Y_2 ) ) + ((4 * B_4 ) * Cs ) )) (Cs) ((Cn - (4 * B_4 ) )) (1)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W o0c1_2 ((iw_2 + 1 ) ÷ 2 ) ) ” 
  &&  “ (o0c2_2 = ((c04_channel (((Output + (Hs * Y_2 ) ) + ((4 * B_4 ) * Cs ) )) (Cs) ((Cn - (4 * B_4 ) )) (2)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W o0c2_2 ((iw_2 + 1 ) ÷ 2 ) ) ” 
  &&  “ (o0c3_2 = ((c04_channel (((Output + (Hs * Y_2 ) ) + ((4 * B_4 ) * Cs ) )) (Cs) ((Cn - (4 * B_4 ) )) (3)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W o0c3_2 ((iw_2 + 1 ) ÷ 2 ) ) ” 
  &&  “ (o1c0_2 = ((c04_channel (((c04_output1 (Output) (Hs) (Y_2) (End)) + ((4 * B_4 ) * Cs ) )) (Cs) ((Cn - (4 * B_4 ) )) (0)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W o1c0_2 ((iw_2 + 1 ) ÷ 2 ) ) ” 
  &&  “ (o1c1_2 = ((c04_channel (((c04_output1 (Output) (Hs) (Y_2) (End)) + ((4 * B_4 ) * Cs ) )) (Cs) ((Cn - (4 * B_4 ) )) (1)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W o1c1_2 ((iw_2 + 1 ) ÷ 2 ) ) ” 
  &&  “ (o1c2_2 = ((c04_channel (((c04_output1 (Output) (Hs) (Y_2) (End)) + ((4 * B_4 ) * Cs ) )) (Cs) ((Cn - (4 * B_4 ) )) (2)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W o1c2_2 ((iw_2 + 1 ) ÷ 2 ) ) ” 
  &&  “ (o1c3_2 = ((c04_channel (((c04_output1 (Output) (Hs) (Y_2) (End)) + ((4 * B_4 ) * Cs ) )) (Cs) ((Cn - (4 * B_4 ) )) (3)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W o1c3_2 ((iw_2 + 1 ) ÷ 2 ) ) ” 
  &&  “ (iw_2 <= (2 * ((iw_2 + 1 ) ÷ 2 ) )) ” 
  &&  “ (c04_progress F O O0_2 Input Zero Weights Output H N Top Cn Hs Cs Start End Y_2 (4 * B_4 ) Lo Hi ) ” 
  &&  “ (prefix_frame O O0_2 Output Hs Cs Cn Start End Y_2 (4 * B_4 ) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (width_progress F O0_2 OC_4 Input Zero Weights Output H N Top Cn Hs Cs End Y_2 B_4 K_2 (bits32 (Lo)) (bits32 (Hi)) ) ”
  &&  (ro_data F )
  **  (out_data W OC_5 )
  **  (UIntArray.full &(( &( "vmin" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1)))))) )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1)))))) ))
.


Lemma checked : test_neon_entail_wit_23_1.
Proof.
unfold test_neon_entail_wit_23_1;intros.
repeat rewrite Z.quot_div_nonneg in * by lia.
assert (HE:2*(K/2)=K) by (apply width_even;assumption||lia).
pose proof (Z.div_mod (N+1) 2 ltac:(lia)) as HND.
pose proof (Z.mod_pos_bound (N+1) 2 ltac:(lia)) as HNR.
assert (HEnd:K/2+2=(N+1)/2) by lia.
match goal with HH:output_layout Output Hs Cs H N Cn End |- _ =>pose proof HH as HLay end.
unfold output_layout in HLay;destruct HLay as [HOut [HStride [HChannel HBound]]].
assert (Hhs:0<Hs) by lia.
assert (Hcs:0<Cs) by nia.
pose proof (tail_history_raw_3 F Input Zero Weights H N Top Cn Y B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption)) as (HO0 & HO1 & HO2 & HO3).
pose proof (tail_channel_two F O O0 OC Input Zero Weights Output H N Top Cn Hs Cs Start End Y B K Lo Hi t131 t132 t104 t105 Hhs Hcs ltac:(lia) ltac:(lia) ltac:(lia) HE HEnd HStride ltac:(lia) HChannel HO0 HO1 HO2 HO3 ltac:(assumption) ltac:(assumption) ltac:(assumption)) as [HPnext HFnext].
rewrite <-(physical_width_store_eq OC Output Hs Cs Cn End Y B K Lo Hi t131 t132 t104 t105 ltac:(lia) HE) in HPnext,HFnext.
unfold physical_width_store,clamp_reg in HPnext,HFnext.
pose proof (channel_counter Cn B ltac:(lia) ltac:(lia) ltac:(lia)) as [Hdoz [HBnext [HBprev HBmax]]].
assert (HKmod:K mod 4=0) by (rewrite <-Z.rem_mod_nonneg by lia;assumption).
pose proof (Z.div_mod K 4 ltac:(lia)) as HKD;rewrite HKmod in HKD.
assert (HDN:N/4=K/4) by (symmetry;apply Z.div_unique with (r:=N-K);lia).
assert (HRound:c_round_down N 4=K).
{rewrite round_down_four;pose proof (Z.div_mod N 4 ltac:(lia)) as HND4;rewrite HDN in HND4;nia. }
rewrite HRound in *;clear HRound.
subst.
match goal with HH:bits32(get F ?p)=bits32 Lo |- _ =>rewrite(duplicate_snapshot F p Lo HH) in * end.
match goal with HH:bits32(get F ?p)=bits32 Hi |- _ =>rewrite(duplicate_snapshot F p Hi HH) in * end.
rewrite Hdoz in *.
replace (sizeof(FLOAT)) with 4%Z by reflexivity.
Left;Exists (physical_width_store OC Output Hs Cs Cn End Y B K Lo Hi t131 t132 t104 t105) (B+1).
unfold physical_width_store,clamp_reg.
replace (B+1-1) with B by ring.
andp_assoc_change.
repeat match goal with |- ?pre |-- “ ?q ” && ?post =>apply(coq_prop_andp_right q post pre);[|first[assumption|reflexivity|scalar_arithmetic]] end.
entailer_with ltac:(first[assumption|reflexivity|lia]).
all: try (replace (4*((N+1)/2)) with (2*K+4*2) by lia;unfold unsigned_last_nbits,c04_u64;normalize_polynomial_mod).
all: try match goal with |- ?lhs=row_base ?i ?zero ?h ?nn ?r =>
 transitivity(c04_u64(row_base i zero h nn r));[unfold unsigned_last_nbits,c04_u64;normalize_polynomial_mod|unfold c04_u64;apply Z.mod_small;eapply row_base_range;eassumption] end.
all: repeat rewrite FloatArray.undef_full_empty.
all: try (entailer_with ltac:(first[assumption|reflexivity|lia])).
all: match goal with |- ?G =>idtac "REMAINING" G end.
Qed.
Print Assumptions checked.
