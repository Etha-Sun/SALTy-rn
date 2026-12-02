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

From C04Actual Require Import AddressFacts ControlFacts ResourceTactics ArithmeticTactics ResourceFlow ChannelFacts MaskFacts RowAdvanceFacts RowControlNext ModularTactics.
From C04Next Require Import ChannelAdvance.
Local Opaque n_vld1q_f32_mix_rel n_vfmaq_laneq_f32_rel.
Definition test_neon_entail_wit_24_2 := 
forall (params_pre: Z) (output_channel_stride_pre: Z) (output_height_stride_pre: Z) (output_channels_pre: Z) (input_padding_top_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (output_y_end_pre: Z) (output_y_start_pre: Z) (input_width_pre: Z) (input_height_pre: Z) (Hi: fp32) (Lo: fp32) (Params: Z) (Cs: Z) (Hs: Z) (Cn: Z) (Top: Z) (Output: Z) (Weights: Z) (Zero: Z) (Input: Z) (End: Z) (Start: Z) (N: Z) (H: Z) (W: (@list Z)) (O: OutState) (F: ROMap) (Y_2: Z) (B: Z) (K: Z) (O0: OutState) (OC_3: OutState) (t131: (@list Z)) (t132: (@list Z)) (t104: (@list Z)) (t105: (@list Z)) (t1: (@list Z)) (t2: (@list Z)) (t3: (@list Z)) (t4: (@list Z)) (t5: (@list Z)) (t6: (@list Z)) (t11: (@list Z)) (t16: (@list Z)) (t21: (@list Z)) (t22: (@list Z)) (t23: (@list Z)) (t24: (@list Z)) (t25: (@list Z)) (t26: (@list Z)) (t31: (@list Z)) (t36: (@list Z)) (t41: (@list Z)) (t46: (@list Z)) (t51: (@list Z)) (t56: (@list Z)) (t61: (@list Z)) (t66: (@list Z)) (t71: (@list Z)) (t76: (@list Z)) (t81: (@list Z)) (t86: (@list Z)) (t87: (@list Z)) (t88: (@list Z)) (t89: (@list Z)) (t90: (@list Z)) (t91: (@list Z)) (t96: (@list Z)) (t101: (@list Z)) (iw: Z) (c: Z) (w: Z) (input_y2: Z) (input_y4: Z) (input_height_stride_2: Z) (input_width_increment_2: Z) (output_width_2: Z) (output_channel_increment_2: Z) (output0: Z) (output1_2: Z) (i0: Z) (i1: Z) (i2: Z) (i3: Z) (i4_2: Z) (o0c0: Z) (o0c1: Z) (o0c2: Z) (o0c3: Z) (o1c0: Z) (o1c1: Z) (o1c2: Z) (o1c3: Z) (retval_2: Z) (OC_4: OutState) (o1c3_2: Z) (o1c2_2: Z) (o1c1_2: Z) (o1c0_2: Z) (o0c3_2: Z) (o0c2_2: Z) (o0c1_2: Z) (o0c0_2: Z) (i4: Z) (i3_2: Z) (i2_2: Z) (i1_2: Z) (i0_2: Z) (w_2: Z) (c_2: Z) (B_2: Z) (output1: Z) (output0_2: Z) (input_y4_2: Z) (input_y2_2: Z) (Y: Z) (output_channel_increment: Z) (output_width: Z) (input_width_increment: Z) (input_height_stride: Z) (PreH1 : (c_2 = 0)) (PreH2 : (input_height_pre = H)) (PreH3 : (input_width_pre = N)) (PreH4 : (output_y_start_pre = Start)) (PreH5 : (output_y_end_pre = End)) (PreH6 : (input_pre = Input)) (PreH7 : (zero_pre = Zero)) (PreH8 : (weights_pre = Weights)) (PreH9 : (output_pre = Output)) (PreH10 : (input_padding_top_pre = Top)) (PreH11 : (output_channels_pre = Cn)) (PreH12 : (output_height_stride_pre = Hs)) (PreH13 : (output_channel_stride_pre = Cs)) (PreH14 : (params_pre = Params)) (PreH15 : (input_domain F Input Zero Weights Params H N Top Start End Cn )) (PreH16 : (output_layout Output Hs Cs H N Cn End )) (PreH17 : (output_owned W Output Hs Cs Cn Start End ((N + 1 ) ÷ 2 ) )) (PreH18 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH19 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH20 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 (Lo)))) (PreH21 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 (Hi)))) (PreH22 : (0 < H)) (PreH23 : (0 < N)) (PreH24 : (0 < Cn)) (PreH25 : (0 <= Top)) (PreH26 : (Top <= 1)) (PreH27 : (0 <= Start)) (PreH28 : (Start < End)) (PreH29 : (input_height_stride = (12 * N ))) (PreH30 : (input_width_increment = (c04_u64 ((12 * (c_round_down (N) (4)) ))))) (PreH31 : (output_width = ((N + 1 ) ÷ 2 ))) (PreH32 : (output_channel_increment = (c04_u64 (((4 * Cs ) - (4 * ((N + 1 ) ÷ 2 ) ) ))))) (PreH33 : (Start <= Y)) (PreH34 : (Y < End)) (PreH35 : (((Y - Start ) % ( 2 ) ) = 0)) (PreH36 : (input_y2_2 = (((2 * Y ) + 2 ) - Top ))) (PreH37 : (input_y4_2 = (((2 * Y ) + 4 ) - Top ))) (PreH38 : (output0_2 = (Output + (Hs * Y ) ))) (PreH39 : (output1 = (c04_output1 (Output) (Hs) (Y) (End)))) (PreH40 : (1 <= B_2)) (PreH41 : ((4 * (B_2 - 1 ) ) < Cn)) (PreH42 : ((4 * B_2 ) <= (Cn + 3 ))) (PreH43 : (c_2 = (c_doz (Cn) ((4 * B_2 ))))) (PreH44 : (w_2 = (Weights + (448 * B_2 ) ))) (PreH45 : (i0_2 = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 0 ))))) (PreH46 : (i1_2 = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 1 ))))) (PreH47 : (i2_2 = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 2 ))))) (PreH48 : (i3_2 = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 3 ))))) (PreH49 : (i4 = (row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 4 ))))) (PreH50 : (o0c0_2 = (c04_u64 (((c04_channel (((Output + (Hs * Y ) ) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (0)) + (4 * Cs ) ))))) (PreH51 : (o0c1_2 = (c04_u64 (((c04_channel (((Output + (Hs * Y ) ) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (1)) + (4 * Cs ) ))))) (PreH52 : (o0c2_2 = (c04_u64 (((c04_channel (((Output + (Hs * Y ) ) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (2)) + (4 * Cs ) ))))) (PreH53 : (o0c3_2 = (c04_u64 (((c04_channel (((Output + (Hs * Y ) ) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (3)) + (4 * Cs ) ))))) (PreH54 : (o1c0_2 = (c04_u64 (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (0)) + (4 * Cs ) ))))) (PreH55 : (o1c1_2 = (c04_u64 (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (1)) + (4 * Cs ) ))))) (PreH56 : (o1c2_2 = (c04_u64 (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (2)) + (4 * Cs ) ))))) (PreH57 : (o1c3_2 = (c04_u64 (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * (B_2 - 1 ) ) * Cs ) )) (Cs) ((Cn - (4 * (B_2 - 1 ) ) )) (3)) + (4 * Cs ) ))))) (PreH58 : (c04_progress F O OC_4 Input Zero Weights Output H N Top Cn Hs Cs Start End Y (4 * B_2 ) Lo Hi )) (PreH59 : (prefix_frame O OC_4 Output Hs Cs Cn Start End Y (4 * B_2 ) ((N + 1 ) ÷ 2 ) )) (PreH60 : (retval_2 = (c_doz (c) (4)))) (PreH61 : (iw <> 3)) (PreH62 : (input_height_pre = H)) (PreH63 : (input_width_pre = N)) (PreH64 : (output_y_start_pre = Start)) (PreH65 : (output_y_end_pre = End)) (PreH66 : (input_pre = Input)) (PreH67 : (zero_pre = Zero)) (PreH68 : (weights_pre = Weights)) (PreH69 : (output_pre = Output)) (PreH70 : (input_padding_top_pre = Top)) (PreH71 : (output_channels_pre = Cn)) (PreH72 : (output_height_stride_pre = Hs)) (PreH73 : (output_channel_stride_pre = Cs)) (PreH74 : (params_pre = Params)) (PreH75 : (input_domain F Input Zero Weights Params H N Top Start End Cn )) (PreH76 : (output_layout Output Hs Cs H N Cn End )) (PreH77 : (output_owned W Output Hs Cs Cn Start End ((N + 1 ) ÷ 2 ) )) (PreH78 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH79 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH80 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 (Lo)))) (PreH81 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 (Hi)))) (PreH82 : (0 < H)) (PreH83 : (0 < N)) (PreH84 : (0 < Cn)) (PreH85 : (0 <= Top)) (PreH86 : (Top <= 1)) (PreH87 : (0 <= Start)) (PreH88 : (Start < End)) (PreH89 : (0 <= K)) (PreH90 : (K <= N)) (PreH91 : ((K % ( 4 ) ) = 0)) (PreH92 : (iw = (N - K ))) (PreH93 : (0 <= iw)) (PreH94 : (iw < 4)) (PreH95 : (0 <= B)) (PreH96 : ((4 * B ) < Cn)) (PreH97 : (c = (Cn - (4 * B ) ))) (PreH98 : (w = (Weights + (448 * B ) ))) (PreH99 : (Start <= Y_2)) (PreH100 : (Y_2 < End)) (PreH101 : (((Y_2 - Start ) % ( 2 ) ) = 0)) (PreH102 : (input_y2 = (((2 * Y_2 ) + 2 ) - Top ))) (PreH103 : (input_y4 = (((2 * Y_2 ) + 4 ) - Top ))) (PreH104 : (input_height_stride_2 = (12 * N ))) (PreH105 : (input_width_increment_2 = (c04_u64 ((12 * (c_round_down (N) (4)) ))))) (PreH106 : (output_width_2 = ((N + 1 ) ÷ 2 ))) (PreH107 : (output_channel_increment_2 = (c04_u64 (((4 * Cs ) - (4 * ((N + 1 ) ÷ 2 ) ) ))))) (PreH108 : (output0 = (Output + (Hs * Y_2 ) ))) (PreH109 : (output1_2 = (c04_output1 (Output) (Hs) (Y_2) (End)))) (PreH110 : (i0 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y_2 ) - Top ) + 0 ))) + (12 * K ) ))) (PreH111 : (i1 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y_2 ) - Top ) + 1 ))) + (12 * K ) ))) (PreH112 : (i2 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y_2 ) - Top ) + 2 ))) + (12 * K ) ))) (PreH113 : (i3 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y_2 ) - Top ) + 3 ))) + (12 * K ) ))) (PreH114 : (i4_2 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y_2 ) - Top ) + 4 ))) + (12 * K ) ))) (PreH115 : (o0c0 = ((c04_channel (((Output + (Hs * Y_2 ) ) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (0)) + (2 * K ) ))) (PreH116 : (output_window W o0c0 ((iw + 1 ) ÷ 2 ) )) (PreH117 : (o0c1 = ((c04_channel (((Output + (Hs * Y_2 ) ) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (1)) + (2 * K ) ))) (PreH118 : (output_window W o0c1 ((iw + 1 ) ÷ 2 ) )) (PreH119 : (o0c2 = ((c04_channel (((Output + (Hs * Y_2 ) ) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (2)) + (2 * K ) ))) (PreH120 : (output_window W o0c2 ((iw + 1 ) ÷ 2 ) )) (PreH121 : (o0c3 = ((c04_channel (((Output + (Hs * Y_2 ) ) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (3)) + (2 * K ) ))) (PreH122 : (output_window W o0c3 ((iw + 1 ) ÷ 2 ) )) (PreH123 : (o1c0 = ((c04_channel (((c04_output1 (Output) (Hs) (Y_2) (End)) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (0)) + (2 * K ) ))) (PreH124 : (output_window W o1c0 ((iw + 1 ) ÷ 2 ) )) (PreH125 : (o1c1 = ((c04_channel (((c04_output1 (Output) (Hs) (Y_2) (End)) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (1)) + (2 * K ) ))) (PreH126 : (output_window W o1c1 ((iw + 1 ) ÷ 2 ) )) (PreH127 : (o1c2 = ((c04_channel (((c04_output1 (Output) (Hs) (Y_2) (End)) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (2)) + (2 * K ) ))) (PreH128 : (output_window W o1c2 ((iw + 1 ) ÷ 2 ) )) (PreH129 : (o1c3 = ((c04_channel (((c04_output1 (Output) (Hs) (Y_2) (End)) + ((4 * B ) * Cs ) )) (Cs) ((Cn - (4 * B ) )) (3)) + (2 * K ) ))) (PreH130 : (output_window W o1c3 ((iw + 1 ) ÷ 2 ) )) (PreH131 : (iw <= (2 * ((iw + 1 ) ÷ 2 ) ))) (PreH132 : (c04_progress F O O0 Input Zero Weights Output H N Top Cn Hs Cs Start End Y_2 (4 * B ) Lo Hi )) (PreH133 : (prefix_frame O O0 Output Hs Cs Cn Start End Y_2 (4 * B ) ((N + 1 ) ÷ 2 ) )) (PreH134 : (width_progress F O0 OC_3 Input Zero Weights Output H N Top Cn Hs Cs End Y_2 B K (bits32 (Lo)) (bits32 (Hi)) )) (PreH135 : (1 <= iw)) (PreH136 : (iw <= 3)) (PreH137 : (merge_tail_6 F Input Zero Weights H N Top Cn Y_2 B K t131 t132 t104 t105 t1 t2 t3 t4 t5 t6 t11 t16 t21 t22 t23 t24 t25 t26 t31 t36 t41 t46 t51 t56 t61 t66 t71 t76 t81 t86 t87 t88 t89 t90 t91 t96 t101 )) ,
  (ro_data F )
  **  (out_data W OC_4 )
  **  (UIntArray.full &(( &( "vmin" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1)))))) )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1)))))) )
  **  (FloatArray.undef_full (o0c3 + (1 * sizeof(FLOAT))) (1 - 1 ) )
  **  (FloatArray.undef_full (o0c2 + (1 * sizeof(FLOAT))) (1 - 1 ) )
  **  (FloatArray.undef_full (o0c1 + (1 * sizeof(FLOAT))) (1 - 1 ) )
  **  (FloatArray.undef_full (o0c0 + (1 * sizeof(FLOAT))) (1 - 1 ) )
  **  (FloatArray.undef_full (o1c3 + (1 * sizeof(FLOAT))) (1 - 1 ) )
  **  (FloatArray.undef_full (o1c2 + (1 * sizeof(FLOAT))) (1 - 1 ) )
  **  (FloatArray.undef_full (o1c1 + (1 * sizeof(FLOAT))) (1 - 1 ) )
  **  (FloatArray.undef_full (o1c0 + (1 * sizeof(FLOAT))) (1 - 1 ) )
|--
  (EX (OC: OutState)  (retval: Z) ,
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
  &&  “ (Start <= (unsigned_last_nbits ((Y + 2 )) (64))) ” 
  &&  “ ((unsigned_last_nbits ((Y + 2 )) (64)) <= (End + 1 )) ” 
  &&  “ ((((unsigned_last_nbits ((Y + 2 )) (64)) - Start ) % ( 2 ) ) = 0) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (output1) (64)) + output_height_stride_pre )) (64)) = (c04_u64 ((Output + (Hs * (Z_min ((unsigned_last_nbits ((Y + 2 )) (64))) (End)) ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (output1) (64)) + output_height_stride_pre )) (64)) + output_height_stride_pre )) (64)) = (c04_u64 ((Output + (Hs * ((Z_min ((unsigned_last_nbits ((Y + 2 )) (64))) (End)) + 1 ) ) )))) ” 
  &&  “ (i4 = (row_base (Input) (Zero) (H) (N) (((2 * (unsigned_last_nbits ((Y + 2 )) (64)) ) - Top )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (i4) (64)) + input_height_stride )) (64)) = (c04_u64 (((row_origin (Input) (Zero) (H) (N) (Top) (Start) ((unsigned_last_nbits ((Y + 2 )) (64)))) + ((12 * N ) * 1 ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (i4) (64)) + input_height_stride )) (64)) + input_height_stride )) (64)) = (c04_u64 (((row_origin (Input) (Zero) (H) (N) (Top) (Start) ((unsigned_last_nbits ((Y + 2 )) (64)))) + ((12 * N ) * 2 ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (i4) (64)) + input_height_stride )) (64)) + input_height_stride )) (64)) + input_height_stride )) (64)) = (c04_u64 (((row_origin (Input) (Zero) (H) (N) (Top) (Start) ((unsigned_last_nbits ((Y + 2 )) (64)))) + ((12 * N ) * 3 ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (i4) (64)) + input_height_stride )) (64)) + input_height_stride )) (64)) + input_height_stride )) (64)) + input_height_stride )) (64)) = (c04_u64 (((row_origin (Input) (Zero) (H) (N) (Top) (Start) ((unsigned_last_nbits ((Y + 2 )) (64)))) + ((12 * N ) * 4 ) )))) ” 
  &&  “ (c04_progress F O OC Input Zero Weights Output H N Top Cn Hs Cs Start End (Z_min ((unsigned_last_nbits ((Y + 2 )) (64))) (End)) 0 Lo Hi ) ” 
  &&  “ (prefix_frame O OC Output Hs Cs Cn Start End (Z_min ((unsigned_last_nbits ((Y + 2 )) (64))) (End)) 0 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_y_start_pre < input_padding_top_pre) ” 
  &&  “ (retval = (c_round_down (input_width_pre) (4))) ” 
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
  &&  (ro_data F )
  **  (out_data W OC )
  **  (UIntArray.full &(( &( "vmin" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1)))))) )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1)))))) ))
  ||
  (EX (OC_2: OutState)  (retval: Z) ,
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
  &&  “ (Start <= (unsigned_last_nbits ((Y + 2 )) (64))) ” 
  &&  “ ((unsigned_last_nbits ((Y + 2 )) (64)) <= (End + 1 )) ” 
  &&  “ ((((unsigned_last_nbits ((Y + 2 )) (64)) - Start ) % ( 2 ) ) = 0) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (output1) (64)) + output_height_stride_pre )) (64)) = (c04_u64 ((Output + (Hs * (Z_min ((unsigned_last_nbits ((Y + 2 )) (64))) (End)) ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (output1) (64)) + output_height_stride_pre )) (64)) + output_height_stride_pre )) (64)) = (c04_u64 ((Output + (Hs * ((Z_min ((unsigned_last_nbits ((Y + 2 )) (64))) (End)) + 1 ) ) )))) ” 
  &&  “ (i4 = (row_base (Input) (Zero) (H) (N) (((2 * (unsigned_last_nbits ((Y + 2 )) (64)) ) - Top )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (i4) (64)) + input_height_stride )) (64)) = (c04_u64 (((row_origin (Input) (Zero) (H) (N) (Top) (Start) ((unsigned_last_nbits ((Y + 2 )) (64)))) + ((12 * N ) * 1 ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (i4) (64)) + input_height_stride )) (64)) + input_height_stride )) (64)) = (c04_u64 (((row_origin (Input) (Zero) (H) (N) (Top) (Start) ((unsigned_last_nbits ((Y + 2 )) (64)))) + ((12 * N ) * 2 ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (i4) (64)) + input_height_stride )) (64)) + input_height_stride )) (64)) + input_height_stride )) (64)) = (c04_u64 (((row_origin (Input) (Zero) (H) (N) (Top) (Start) ((unsigned_last_nbits ((Y + 2 )) (64)))) + ((12 * N ) * 3 ) )))) ” 
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (i4) (64)) + input_height_stride )) (64)) + input_height_stride )) (64)) + input_height_stride )) (64)) + input_height_stride )) (64)) = (c04_u64 (((row_origin (Input) (Zero) (H) (N) (Top) (Start) ((unsigned_last_nbits ((Y + 2 )) (64)))) + ((12 * N ) * 4 ) )))) ” 
  &&  “ (c04_progress F O OC_2 Input Zero Weights Output H N Top Cn Hs Cs Start End (Z_min ((unsigned_last_nbits ((Y + 2 )) (64))) (End)) 0 Lo Hi ) ” 
  &&  “ (prefix_frame O OC_2 Output Hs Cs Cn Start End (Z_min ((unsigned_last_nbits ((Y + 2 )) (64))) (End)) 0 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_y_start_pre >= input_padding_top_pre) ” 
  &&  “ (retval = (c_round_down (input_width_pre) (4))) ” 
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
  &&  (ro_data F )
  **  (out_data W OC_2 )
  **  (UIntArray.full &(( &( "vmin" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1)))))) )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1)))))) ))
.


Lemma checked : test_neon_entail_wit_24_2.
Proof.
unfold test_neon_entail_wit_24_2; intros.
assert (Hdone:Cn<=4*B_2) by
 (match goal with HH:?c=c_doz Cn (4*B_2), HZ:?c=0 |- _ => unfold c_doz in HH;lia end).
repeat rewrite Z.quot_div_nonneg in * by lia.
pose proof (progress_next_row F O OC_4 Input Zero Weights Output H N Top Cn Hs Cs Start End Y (4*B_2) Lo Hi ltac:(lia) ltac:(lia) Hdone ltac:(assumption)) as HPnext.
pose proof (prefix_next_row O OC_4 Output Hs Cs Cn Start End ((N+1)/2) Y (4*B_2) ltac:(lia) ltac:(lia) Hdone ltac:(assumption)) as HFnext.
pose proof (row_scalar_bounds F Input Zero Weights Params H N Top Start End Cn Y ltac:(assumption) ltac:(lia)) as Hbounds.
decompose [and] Hbounds; clear Hbounds.
subst.
replace (sizeof(FLOAT)) with 4%Z by reflexivity.
assert (HYnew:0<=Y+2<2^64) by lia.
rewrite (unsigned_last_nbits_eq (Y+2) 64 HYnew).
rewrite (row_origin_later Input Zero H N Top Start (Y+2) ltac:(lia)).
replace (2*(Y+2)-Top) with (2*Y-Top+4) by ring.
unfold Z_min.
destruct (Z.ltb_spec Start Top); [Left|Right]; Exists OC_4 (c_round_down N 4);
 andp_assoc_change;
 repeat match goal with |- ?pre |-- “ ?q ” && ?post =>
 apply (coq_prop_andp_right q post pre); [|first [assumption|reflexivity|scalar_arithmetic|apply row_parity_next;[lia|assumption]]]
 end;
 entailer_with ltac:(first [assumption|reflexivity|lia]).
all: try (apply row_parity_next;[lia|assumption]).
all: try (unfold unsigned_last_nbits,c04_u64; normalize_polynomial_mod).
all: try (unfold c04_output1;
 destruct (Z.ltb_spec End (Y+2));
 [assert (HE:End=Y+1) by lia;rewrite HE;rewrite Z.min_r by lia
 |rewrite Z.min_l by lia];
 unfold unsigned_last_nbits,c04_u64;normalize_polynomial_mod).
all: repeat rewrite FloatArray.undef_full_empty.
all: try (entailer_with ltac:(first [assumption|reflexivity|lia])).
Qed.
Print Assumptions checked.
