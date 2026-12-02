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
From C04Actual Require Import WidthReadFacts.
From C04Tile Require Import WidthRawLiteralCarry WidthNextCarry WidthProgressStep WidthObservedOpaque WidthPhysicalStores DuplicateRead ClampObservation OutputWindowStep.
Local Opaque nl_fma nl_fmin nl_fmax step_A order_A  n_vld1q_f32_mix_rel n_vfmaq_laneq_f32_rel.
Definition test_neon_entail_wit_14 := 
(
forall (params_pre: Z) (output_channel_stride_pre: Z) (output_height_stride_pre: Z) (output_channels_pre: Z) (input_padding_top_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (output_y_end_pre: Z) (output_y_start_pre: Z) (input_width_pre: Z) (input_height_pre: Z) (Hi: fp32) (Lo: fp32) (Params: Z) (Cs: Z) (Hs: Z) (Cn: Z) (Top: Z) (Output: Z) (Weights: Z) (Zero: Z) (Input: Z) (End: Z) (Start: Z) (N: Z) (H: Z) (W: (@list Z)) (O: OutState) (F: ROMap) (Y: Z) (B_3: Z) (K_3: Z) (O0_3: OutState) (OC_4: OutState) (r147: (@list Z)) (r148: (@list Z)) (r149: (@list Z)) (r150: (@list Z)) (r1: (@list Z)) (r2: (@list Z)) (r3: (@list Z)) (r4: (@list Z)) (r5: (@list Z)) (r6: (@list Z)) (r11: (@list Z)) (r16: (@list Z)) (r21: (@list Z)) (r22: (@list Z)) (r23: (@list Z)) (r24: (@list Z)) (r25: (@list Z)) (r26: (@list Z)) (r31: (@list Z)) (r36: (@list Z)) (r41: (@list Z)) (r46: (@list Z)) (r51: (@list Z)) (r56: (@list Z)) (r61: (@list Z)) (r66: (@list Z)) (r71: (@list Z)) (r76: (@list Z)) (r81: (@list Z)) (r86: (@list Z)) (r87: (@list Z)) (r88: (@list Z)) (r89: (@list Z)) (r90: (@list Z)) (r91: (@list Z)) (r96: (@list Z)) (r101: (@list Z)) (r106: (@list Z)) (r111: (@list Z)) (r116: (@list Z)) (r121: (@list Z)) (r126: (@list Z)) (r131: (@list Z)) (r136: (@list Z)) (r141: (@list Z)) (r146: (@list Z)) (iw: Z) (c: Z) (w: Z) (input_y2: Z) (input_y4: Z) (input_height_stride: Z) (input_width_increment: Z) (output_width: Z) (output_channel_increment: Z) (output0: Z) (output1: Z) (i0: Z) (i1: Z) (i2: Z) (i3: Z) (i4: Z) (o0c0: Z) (o0c1: Z) (o0c2: Z) (o0c3: Z) (o1c0: Z) (o1c1: Z) (o1c2: Z) (o1c3: Z) (PreH1 : (input_height_pre = H)) (PreH2 : (input_width_pre = N)) (PreH3 : (output_y_start_pre = Start)) (PreH4 : (output_y_end_pre = End)) (PreH5 : (input_pre = Input)) (PreH6 : (zero_pre = Zero)) (PreH7 : (weights_pre = Weights)) (PreH8 : (output_pre = Output)) (PreH9 : (input_padding_top_pre = Top)) (PreH10 : (output_channels_pre = Cn)) (PreH11 : (output_height_stride_pre = Hs)) (PreH12 : (output_channel_stride_pre = Cs)) (PreH13 : (params_pre = Params)) (PreH14 : (input_domain F Input Zero Weights Params H N Top Start End Cn )) (PreH15 : (output_layout Output Hs Cs H N Cn End )) (PreH16 : (output_owned W Output Hs Cs Cn Start End ((N + 1 ) ÷ 2 ) )) (PreH17 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH18 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH19 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 (Lo)))) (PreH20 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 (Hi)))) (PreH21 : (0 < H)) (PreH22 : (0 < N)) (PreH23 : (0 < Cn)) (PreH24 : (0 <= Top)) (PreH25 : (Top <= 1)) (PreH26 : (0 <= Start)) (PreH27 : (Start < End)) (PreH28 : (0 <= K_3)) (PreH29 : (K_3 <= N)) (PreH30 : ((K_3 % ( 4 ) ) = 0)) (PreH31 : (iw = (N - K_3 ))) (PreH32 : (0 <= B_3)) (PreH33 : ((4 * B_3 ) < Cn)) (PreH34 : (c = (Cn - (4 * B_3 ) ))) (PreH35 : (w = (Weights + (448 * B_3 ) ))) (PreH36 : (Start <= Y)) (PreH37 : (Y < End)) (PreH38 : (((Y - Start ) % ( 2 ) ) = 0)) (PreH39 : (input_y2 = (((2 * Y ) + 2 ) - Top ))) (PreH40 : (input_y4 = (((2 * Y ) + 4 ) - Top ))) (PreH41 : (input_height_stride = (12 * N ))) (PreH42 : (input_width_increment = (c04_u64 ((12 * (c_round_down (N) (4)) ))))) (PreH43 : (output_width = ((N + 1 ) ÷ 2 ))) (PreH44 : (output_channel_increment = (c04_u64 (((4 * Cs ) - (4 * ((N + 1 ) ÷ 2 ) ) ))))) (PreH45 : (output0 = (Output + (Hs * Y ) ))) (PreH46 : (output1 = (c04_output1 (Output) (Hs) (Y) (End)))) (PreH47 : (i0 = (((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 0 ))) + (12 * K_3 ) ) + 48 ))) (PreH48 : (i1 = (((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 1 ))) + (12 * K_3 ) ) + 48 ))) (PreH49 : (i2 = (((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 2 ))) + (12 * K_3 ) ) + 48 ))) (PreH50 : (i3 = (((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 3 ))) + (12 * K_3 ) ) + 48 ))) (PreH51 : (i4 = (((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 4 ))) + (12 * K_3 ) ) + 48 ))) (PreH52 : (o0c0 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (0)) + (2 * K_3 ) ))) (PreH53 : (output_window W o0c0 ((iw + 1 ) ÷ 2 ) )) (PreH54 : (o0c1 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (1)) + (2 * K_3 ) ))) (PreH55 : (output_window W o0c1 ((iw + 1 ) ÷ 2 ) )) (PreH56 : (o0c2 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (2)) + (2 * K_3 ) ))) (PreH57 : (output_window W o0c2 ((iw + 1 ) ÷ 2 ) )) (PreH58 : (o0c3 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (3)) + (2 * K_3 ) ))) (PreH59 : (output_window W o0c3 ((iw + 1 ) ÷ 2 ) )) (PreH60 : (o1c0 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (0)) + (2 * K_3 ) ))) (PreH61 : (output_window W o1c0 ((iw + 1 ) ÷ 2 ) )) (PreH62 : (o1c1 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (1)) + (2 * K_3 ) ))) (PreH63 : (output_window W o1c1 ((iw + 1 ) ÷ 2 ) )) (PreH64 : (o1c2 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (2)) + (2 * K_3 ) ))) (PreH65 : (output_window W o1c2 ((iw + 1 ) ÷ 2 ) )) (PreH66 : (o1c3 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (3)) + (2 * K_3 ) ))) (PreH67 : (output_window W o1c3 ((iw + 1 ) ÷ 2 ) )) (PreH68 : (iw <= (2 * ((iw + 1 ) ÷ 2 ) ))) (PreH69 : (c04_progress F O O0_3 Input Zero Weights Output H N Top Cn Hs Cs Start End Y (4 * B_3 ) Lo Hi )) (PreH70 : (prefix_frame O O0_3 Output Hs Cs Cn Start End Y (4 * B_3 ) ((N + 1 ) ÷ 2 ) )) (PreH71 : (width_progress F O0_3 OC_4 Input Zero Weights Output H N Top Cn Hs Cs End Y B_3 K_3 (bits32 (Lo)) (bits32 (Hi)) )) (PreH72 : (4 <= iw)) (PreH73 : (merge_width_108 F Input Zero Weights H N Top Cn Y B_3 K_3 r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 )) ,
  (out_data W (put_store_two ((put_store_two ((put_store_two ((put_store_two ((put_store_two ((put_store_two ((put_store_two ((put_store_two (OC_4) (o1c0) ((n_vget_low_f32 ((n_vzip1q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r148) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r150) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (o1c1) ((n_vget_high_f32 ((n_vzip1q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r148) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r150) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (o1c2) ((n_vget_low_f32 ((n_vzip2q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r148) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r150) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (o1c3) ((n_vget_high_f32 ((n_vzip2q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r148) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r150) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (o0c0) ((n_vget_low_f32 ((n_vzip1q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r147) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r149) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (o0c1) ((n_vget_high_f32 ((n_vzip1q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r147) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r149) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (o0c2) ((n_vget_low_f32 ((n_vzip2q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r147) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r149) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (o0c3) ((n_vget_high_f32 ((n_vzip2q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r147) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r149) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1)))))))))))))) )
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
  **  (UIntArray.full &(( &( "vi4x0" ) )->ₛ "s") 4 r91 )
  **  (UIntArray.full &(( &( "vi3x0" ) )->ₛ "s") 4 r90 )
  **  (UIntArray.full &(( &( "vi2x0" ) )->ₛ "s") 4 r89 )
  **  (UIntArray.full &(( &( "vi1x0" ) )->ₛ "s") 4 r88 )
  **  (UIntArray.full &(( &( "vi0x0" ) )->ₛ "s") 4 r87 )
  **  (ro_data F )
|--
  EX (OC_3: OutState)  (O0_2: OutState)  (B_2: Z)  (K_2: Z)  (OC: OutState)  (G0: Z)  (G1: Z)  (G2: Z)  (G3: Z)  (G4: Z)  (G5: Z)  (G6: Z)  (G7: Z)  (G8: Z)  (G9: Z)  (G10: Z)  (G11: Z)  (G12: Z)  (G13: Z)  (G14: Z)  (G15: Z)  (G16: Z)  (G17: Z)  (G18: Z)  (G19: Z)  (G20: Z)  (G21: Z)  (G22: Z)  (G23: Z) ,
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
  &&  “ (0 <= K_2) ” 
  &&  “ (K_2 <= N) ” 
  &&  “ ((K_2 % ( 4 ) ) = 0) ” 
  &&  “ ((iw - 4 ) = (N - K_2 )) ” 
  &&  “ (0 <= B_2) ” 
  &&  “ ((4 * B_2 ) < Cn) ” 
  &&  “ (c = (Cn - (4 * B_2 ) )) ” 
  &&  “ (w = (Weights + (448 * B_2 ) )) ” 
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
  &&  “ (i0 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 0 ))) + (12 * K_2 ) )) ” 
  &&  “ (i1 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 1 ))) + (12 * K_2 ) )) ” 
  &&  “ (i2 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 2 ))) + (12 * K_2 ) )) ” 
  &&  “ (i3 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 3 ))) + (12 * K_2 ) )) ” 
  &&  “ (i4 = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 4 ))) + (12 * K_2 ) )) ” 
  &&  “ ((o0c0 + (2 * sizeof(FLOAT))) = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (0)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (o0c0 + (2 * sizeof(FLOAT))) (((iw - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((o0c1 + (2 * sizeof(FLOAT))) = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (1)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (o0c1 + (2 * sizeof(FLOAT))) (((iw - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((o0c2 + (2 * sizeof(FLOAT))) = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (2)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (o0c2 + (2 * sizeof(FLOAT))) (((iw - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((o0c3 + (2 * sizeof(FLOAT))) = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (3)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (o0c3 + (2 * sizeof(FLOAT))) (((iw - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((o1c0 + (2 * sizeof(FLOAT))) = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (0)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (o1c0 + (2 * sizeof(FLOAT))) (((iw - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((o1c1 + (2 * sizeof(FLOAT))) = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (1)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (o1c1 + (2 * sizeof(FLOAT))) (((iw - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((o1c2 + (2 * sizeof(FLOAT))) = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (2)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (o1c2 + (2 * sizeof(FLOAT))) (((iw - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((o1c3 + (2 * sizeof(FLOAT))) = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (3)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (o1c3 + (2 * sizeof(FLOAT))) (((iw - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((iw - 4 ) <= (2 * (((iw - 4 ) + 1 ) ÷ 2 ) )) ” 
  &&  “ (c04_progress F O O0_2 Input Zero Weights Output H N Top Cn Hs Cs Start End Y (4 * B_2 ) Lo Hi ) ” 
  &&  “ (prefix_frame O O0_2 Output Hs Cs Cn Start End Y (4 * B_2 ) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (width_progress F O0_2 OC_3 Input Zero Weights Output H N Top Cn Hs Cs End Y B_2 K_2 (bits32 (Lo)) (bits32 (Hi)) ) ” 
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
  &&  “ (c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End G0 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 G17 G18 G19 G20 G21 G22 G23 ) ” 
  &&  “ (output_window W G16 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G17 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G18 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G19 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G20 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G21 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G22 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G23 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (2 <= ((N + 1 ) ÷ 2 )) ” 
  &&  “ (c04_progress F O OC Input Zero Weights Output H N Top Cn Hs Cs Start End G4 (Cn - G15 ) Lo Hi ) ” 
  &&  “ (prefix_frame O OC Output Hs Cs Cn Start End G4 (Cn - G15 ) ((N + 1 ) ÷ 2 ) ) ”
  &&  (ro_data F )
  **  (out_data W OC_3 )
  **  (UIntArray.full &(( &( "vmin" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1)))))) )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1)))))) )
  **  (UIntArray.full &(( &( "vi0x0" ) )->ₛ "s") 4 (width_carry (F) ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 0 )))) (((3 * N ) + 3 )) (K_2)) )
  **  (UIntArray.full &(( &( "vi1x0" ) )->ₛ "s") 4 (width_carry (F) ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 1 )))) (((3 * N ) + 3 )) (K_2)) )
  **  (UIntArray.full &(( &( "vi2x0" ) )->ₛ "s") 4 (width_carry (F) ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 2 )))) (((3 * N ) + 3 )) (K_2)) )
  **  (UIntArray.full &(( &( "vi3x0" ) )->ₛ "s") 4 (width_carry (F) ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 3 )))) (((3 * N ) + 3 )) (K_2)) )
  **  (UIntArray.full &(( &( "vi4x0" ) )->ₛ "s") 4 (width_carry (F) ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 4 )))) (((3 * N ) + 3 )) (K_2)) )
) \/
(
forall (params_pre: Z) (output_channel_stride_pre: Z) (output_height_stride_pre: Z) (output_channels_pre: Z) (input_padding_top_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (output_y_end_pre: Z) (output_y_start_pre: Z) (input_width_pre: Z) (input_height_pre: Z) (Hi: fp32) (Lo: fp32) (Params: Z) (Cs: Z) (Hs: Z) (Cn: Z) (Top: Z) (Output: Z) (Weights: Z) (Zero: Z) (Input: Z) (End: Z) (Start: Z) (N: Z) (H: Z) (W: (@list Z)) (O: OutState) (F: ROMap) (Y: Z) (B_3: Z) (K_3: Z) (O0_3: OutState) (OC_4: OutState) (r147: (@list Z)) (r148: (@list Z)) (r149: (@list Z)) (r150: (@list Z)) (r1: (@list Z)) (r2: (@list Z)) (r3: (@list Z)) (r4: (@list Z)) (r5: (@list Z)) (r6: (@list Z)) (r11: (@list Z)) (r16: (@list Z)) (r21: (@list Z)) (r22: (@list Z)) (r23: (@list Z)) (r24: (@list Z)) (r25: (@list Z)) (r26: (@list Z)) (r31: (@list Z)) (r36: (@list Z)) (r41: (@list Z)) (r46: (@list Z)) (r51: (@list Z)) (r56: (@list Z)) (r61: (@list Z)) (r66: (@list Z)) (r71: (@list Z)) (r76: (@list Z)) (r81: (@list Z)) (r86: (@list Z)) (r87: (@list Z)) (r88: (@list Z)) (r89: (@list Z)) (r90: (@list Z)) (r91: (@list Z)) (r96: (@list Z)) (r101: (@list Z)) (r106: (@list Z)) (r111: (@list Z)) (r116: (@list Z)) (r121: (@list Z)) (r126: (@list Z)) (r131: (@list Z)) (r136: (@list Z)) (r141: (@list Z)) (r146: (@list Z)) (iw: Z) (c: Z) (w: Z) (input_y2: Z) (input_y4: Z) (input_height_stride: Z) (input_width_increment: Z) (output_width: Z) (output_channel_increment: Z) (output0: Z) (output1: Z) (i0: Z) (i1: Z) (i2: Z) (i3: Z) (i4: Z) (o0c0: Z) (o0c1: Z) (o0c2: Z) (o0c3: Z) (o1c0: Z) (o1c1: Z) (o1c2: Z) (o1c3: Z) (PreH1 : (input_height_pre = H)) (PreH2 : (input_width_pre = N)) (PreH3 : (output_y_start_pre = Start)) (PreH4 : (output_y_end_pre = End)) (PreH5 : (input_pre = Input)) (PreH6 : (zero_pre = Zero)) (PreH7 : (weights_pre = Weights)) (PreH8 : (output_pre = Output)) (PreH9 : (input_padding_top_pre = Top)) (PreH10 : (output_channels_pre = Cn)) (PreH11 : (output_height_stride_pre = Hs)) (PreH12 : (output_channel_stride_pre = Cs)) (PreH13 : (params_pre = Params)) (PreH14 : (input_domain F Input Zero Weights Params H N Top Start End Cn )) (PreH15 : (output_layout Output Hs Cs H N Cn End )) (PreH16 : (output_owned W Output Hs Cs Cn Start End ((N + 1 ) ÷ 2 ) )) (PreH17 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH18 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH19 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 (Lo)))) (PreH20 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 (Hi)))) (PreH21 : (0 < H)) (PreH22 : (0 < N)) (PreH23 : (0 < Cn)) (PreH24 : (0 <= Top)) (PreH25 : (Top <= 1)) (PreH26 : (0 <= Start)) (PreH27 : (Start < End)) (PreH28 : (0 <= K_3)) (PreH29 : (K_3 <= N)) (PreH30 : ((K_3 % ( 4 ) ) = 0)) (PreH31 : (iw = (N - K_3 ))) (PreH32 : (0 <= B_3)) (PreH33 : ((4 * B_3 ) < Cn)) (PreH34 : (c = (Cn - (4 * B_3 ) ))) (PreH35 : (w = (Weights + (448 * B_3 ) ))) (PreH36 : (Start <= Y)) (PreH37 : (Y < End)) (PreH38 : (((Y - Start ) % ( 2 ) ) = 0)) (PreH39 : (input_y2 = (((2 * Y ) + 2 ) - Top ))) (PreH40 : (input_y4 = (((2 * Y ) + 4 ) - Top ))) (PreH41 : (input_height_stride = (12 * N ))) (PreH42 : (input_width_increment = (c04_u64 ((12 * (c_round_down (N) (4)) ))))) (PreH43 : (output_width = ((N + 1 ) ÷ 2 ))) (PreH44 : (output_channel_increment = (c04_u64 (((4 * Cs ) - (4 * ((N + 1 ) ÷ 2 ) ) ))))) (PreH45 : (output0 = (Output + (Hs * Y ) ))) (PreH46 : (output1 = (c04_output1 (Output) (Hs) (Y) (End)))) (PreH47 : (i0 = (((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 0 ))) + (12 * K_3 ) ) + 48 ))) (PreH48 : (i1 = (((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 1 ))) + (12 * K_3 ) ) + 48 ))) (PreH49 : (i2 = (((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 2 ))) + (12 * K_3 ) ) + 48 ))) (PreH50 : (i3 = (((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 3 ))) + (12 * K_3 ) ) + 48 ))) (PreH51 : (i4 = (((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 4 ))) + (12 * K_3 ) ) + 48 ))) (PreH52 : (o0c0 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (0)) + (2 * K_3 ) ))) (PreH53 : (output_window W o0c0 ((iw + 1 ) ÷ 2 ) )) (PreH54 : (o0c1 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (1)) + (2 * K_3 ) ))) (PreH55 : (output_window W o0c1 ((iw + 1 ) ÷ 2 ) )) (PreH56 : (o0c2 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (2)) + (2 * K_3 ) ))) (PreH57 : (output_window W o0c2 ((iw + 1 ) ÷ 2 ) )) (PreH58 : (o0c3 = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (3)) + (2 * K_3 ) ))) (PreH59 : (output_window W o0c3 ((iw + 1 ) ÷ 2 ) )) (PreH60 : (o1c0 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (0)) + (2 * K_3 ) ))) (PreH61 : (output_window W o1c0 ((iw + 1 ) ÷ 2 ) )) (PreH62 : (o1c1 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (1)) + (2 * K_3 ) ))) (PreH63 : (output_window W o1c1 ((iw + 1 ) ÷ 2 ) )) (PreH64 : (o1c2 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (2)) + (2 * K_3 ) ))) (PreH65 : (output_window W o1c2 ((iw + 1 ) ÷ 2 ) )) (PreH66 : (o1c3 = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (3)) + (2 * K_3 ) ))) (PreH67 : (output_window W o1c3 ((iw + 1 ) ÷ 2 ) )) (PreH68 : (iw <= (2 * ((iw + 1 ) ÷ 2 ) ))) (PreH69 : (c04_progress F O O0_3 Input Zero Weights Output H N Top Cn Hs Cs Start End Y (4 * B_3 ) Lo Hi )) (PreH70 : (prefix_frame O O0_3 Output Hs Cs Cn Start End Y (4 * B_3 ) ((N + 1 ) ÷ 2 ) )) (PreH71 : (width_progress F O0_3 OC_4 Input Zero Weights Output H N Top Cn Hs Cs End Y B_3 K_3 (bits32 (Lo)) (bits32 (Hi)) )) (PreH72 : (4 <= iw)) (PreH73 : (merge_width_108 F Input Zero Weights H N Top Cn Y B_3 K_3 r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 )) ,
  (FloatArray.undef_full (o0c3 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o0c2 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o0c1 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o0c0 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o1c3 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o1c2 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o1c1 + (2 * sizeof(FLOAT))) (2 - 2 ) )
  **  (FloatArray.undef_full (o1c0 + (2 * sizeof(FLOAT))) (2 - 2 ) )
|--
  EX (O0_2: OutState)  (B_2: Z)  (K_2: Z)  (OC: OutState)  (G0: Z)  (G1: Z)  (G2: Z)  (G3: Z)  (G4: Z)  (G5: Z)  (G6: Z)  (G7: Z)  (G8: Z)  (G9: Z)  (G10: Z)  (G11: Z)  (G12: Z)  (G13: Z)  (G14: Z)  (G15: Z)  (G16: Z)  (G17: Z)  (G18: Z)  (G19: Z)  (G20: Z)  (G21: Z)  (G22: Z)  (G23: Z) ,
  “ (r87 = (width_carry (F) ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 0 )))) (((3 * N ) + 3 )) (K_2))) ” 
  &&  “ (r88 = (width_carry (F) ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 1 )))) (((3 * N ) + 3 )) (K_2))) ” 
  &&  “ (r89 = (width_carry (F) ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 2 )))) (((3 * N ) + 3 )) (K_2))) ” 
  &&  “ (r90 = (width_carry (F) ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 3 )))) (((3 * N ) + 3 )) (K_2))) ” 
  &&  “ (r91 = (width_carry (F) ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 4 )))) (((3 * N ) + 3 )) (K_2))) ” 
  &&  “ (0 <= K_2) ” 
  &&  “ (K_2 <= N) ” 
  &&  “ ((K_2 % ( 4 ) ) = 0) ” 
  &&  “ (((N - K_3 ) - 4 ) = (N - K_2 )) ” 
  &&  “ (0 <= B_2) ” 
  &&  “ ((4 * B_2 ) < Cn) ” 
  &&  “ ((Cn - (4 * B_3 ) ) = (Cn - (4 * B_2 ) )) ” 
  &&  “ ((Weights + (448 * B_3 ) ) = (Weights + (448 * B_2 ) )) ” 
  &&  “ ((((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 0 ))) + (12 * K_3 ) ) + 48 ) = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 0 ))) + (12 * K_2 ) )) ” 
  &&  “ ((((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 1 ))) + (12 * K_3 ) ) + 48 ) = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 1 ))) + (12 * K_2 ) )) ” 
  &&  “ ((((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 2 ))) + (12 * K_3 ) ) + 48 ) = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 2 ))) + (12 * K_2 ) )) ” 
  &&  “ ((((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 3 ))) + (12 * K_3 ) ) + 48 ) = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 3 ))) + (12 * K_2 ) )) ” 
  &&  “ ((((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 4 ))) + (12 * K_3 ) ) + 48 ) = ((row_base (Input) (Zero) (H) (N) ((((2 * Y ) - Top ) + 4 ))) + (12 * K_2 ) )) ” 
  &&  “ ((((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (0)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (0)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (0)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) ((((N - K_3 ) - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (1)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (1)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (1)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) ((((N - K_3 ) - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (2)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (2)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (2)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) ((((N - K_3 ) - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (3)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) = ((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (3)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (3)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) ((((N - K_3 ) - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (0)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (0)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (0)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) ((((N - K_3 ) - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (1)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (1)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (1)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) ((((N - K_3 ) - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (2)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (2)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (2)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) ((((N - K_3 ) - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ ((((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (3)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) = ((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_2 ) * Cs ) )) (Cs) ((Cn - (4 * B_2 ) )) (3)) + (2 * K_2 ) )) ” 
  &&  “ (output_window W (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (3)) + (2 * K_3 ) ) + (2 * sizeof(FLOAT))) ((((N - K_3 ) - 4 ) + 1 ) ÷ 2 ) ) ” 
  &&  “ (((N - K_3 ) - 4 ) <= (2 * ((((N - K_3 ) - 4 ) + 1 ) ÷ 2 ) )) ” 
  &&  “ (c04_progress F O O0_2 Input Zero Weights Output H N Top Cn Hs Cs Start End Y (4 * B_2 ) Lo Hi ) ” 
  &&  “ (prefix_frame O O0_2 Output Hs Cs Cn Start End Y (4 * B_2 ) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (width_progress F O0_2 (put_store_two ((put_store_two ((put_store_two ((put_store_two ((put_store_two ((put_store_two ((put_store_two ((put_store_two (OC_4) (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (0)) + (2 * K_3 ) )) ((n_vget_low_f32 ((n_vzip1q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r148) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r150) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (1)) + (2 * K_3 ) )) ((n_vget_high_f32 ((n_vzip1q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r148) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r150) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (2)) + (2 * K_3 ) )) ((n_vget_low_f32 ((n_vzip2q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r148) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r150) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (((c04_channel (((c04_output1 (Output) (Hs) (Y) (End)) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (3)) + (2 * K_3 ) )) ((n_vget_high_f32 ((n_vzip2q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r148) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r150) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (0)) + (2 * K_3 ) )) ((n_vget_low_f32 ((n_vzip1q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r147) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r149) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (1)) + (2 * K_3 ) )) ((n_vget_high_f32 ((n_vzip1q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r147) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r149) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (2)) + (2 * K_3 ) )) ((n_vget_low_f32 ((n_vzip2q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r147) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r149) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))))))))) (((c04_channel (((Output + (Hs * Y ) ) + ((4 * B_3 ) * Cs ) )) (Cs) ((Cn - (4 * B_3 ) )) (3)) + (2 * K_3 ) )) ((n_vget_high_f32 ((n_vzip2q_f32 ((n_vminq_f32 ((n_vmaxq_f32 (r147) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1))))))))) ((n_vminq_f32 ((n_vmaxq_f32 (r149) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1))))))))) ((n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((Params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1)))))))))))))) Input Zero Weights Output H N Top Cn Hs Cs End Y B_2 K_2 (bits32 (Lo)) (bits32 (Hi)) ) ” 
  &&  “ (c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End G0 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 G17 G18 G19 G20 G21 G22 G23 ) ” 
  &&  “ (output_window W G16 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G17 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G18 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G19 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G20 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G21 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G22 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G23 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (2 <= ((N + 1 ) ÷ 2 )) ” 
  &&  “ (c04_progress F O OC Input Zero Weights Output H N Top Cn Hs Cs Start End G4 (Cn - G15 ) Lo Hi ) ” 
  &&  “ (prefix_frame O OC Output Hs Cs Cn Start End G4 (Cn - G15 ) ((N + 1 ) ÷ 2 ) ) ”
  &&  emp
).


Lemma checked : test_neon_entail_wit_14.
Proof.
unfold test_neon_entail_wit_14; right;intros.
repeat rewrite Z.quot_div_nonneg in * by lia.
assert (HE:2*(K_3/2)=K_3) by (apply width_even;assumption||lia).
assert (Hnewrem:Z.rem (K_3+4) 4=0).
{ rewrite Z.rem_mod_nonneg by lia;rewrite Z.add_mod by lia;assert (Hmod:K_3 mod 4=0) by (rewrite <-Z.rem_mod_nonneg by lia;assumption);rewrite Hmod;reflexivity. }
match goal with HH:output_layout Output Hs Cs H N Cn End |- _ => pose proof HH as HLay end.
unfold output_layout in HLay;destruct HLay as [HOut [HStride [HChannel HBound]]].
pose proof (Z.div_mod (N+1) 2 ltac:(lia)) as HND.
pose proof (Z.mod_pos_bound (N+1) 2 ltac:(lia)) as HNR.
assert (Hhs:0<Hs) by lia.
assert (Hcs:0<Cs) by nia.
pose proof (width_history_raw F Input Zero Weights H N Top Cn Y B_3 K_3 r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(assumption)) as (HO0 & HO1 & HO2 & HO3).
pose proof (width_history_next_carry F Input Zero Weights H N Top Cn Y B_3 K_3 r147 r148 r149 r150 r1 r2 r3 r4 r5 r6 r11 r16 r21 r22 r23 r24 r25 r26 r31 r36 r41 r46 r51 r56 r61 r66 r71 r76 r81 r86 r87 r88 r89 r90 r91 r96 r101 r106 r111 r116 r121 r126 r131 r136 r141 r146 ltac:(lia) ltac:(lia) ltac:(assumption)) as (HC0 & HC1 & HC2 & HC3 & HC4).
pose proof (width_progress_full_step F O0_3 OC_4 Input Zero Weights Output H N Top Cn Hs Cs End Y B_3 K_3 Lo Hi r147 r148 r149 r150 Hhs Hcs ltac:(lia) ltac:(lia) ltac:(lia) HE ltac:(lia) HStride ltac:(lia) HChannel HO0 HO1 HO2 HO3 ltac:(assumption)) as HPnew.
rewrite <- (physical_width_store_eq OC_4 Output Hs Cs Cn End Y B_3 K_3 Lo Hi r147 r148 r149 r150 ltac:(lia) HE) in HPnew.
unfold physical_width_store,clamp_reg in HPnew.
assert (HYpar:(Y-Start) mod 2=0) by (rewrite <-Z.rem_mod_nonneg by lia;assumption).
assert (HChan:c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End (12*N) (c04_u64(12*c_round_down N 4)) ((N+1)/2) (c04_u64(4*Cs-4*((N+1)/2))) Y (2*Y+2-Top) (2*Y+4-Top) (row_base Input Zero H N (2*Y-Top+0)) (row_base Input Zero H N (2*Y-Top+1)) (row_base Input Zero H N (2*Y-Top+2)) (row_base Input Zero H N (2*Y-Top+3)) (row_base Input Zero H N (2*Y-Top+4)) (Output+Hs*Y) (c04_output1 Output Hs Y End) (Weights+448*B_3) (Cn-4*B_3) (Output+Hs*Y+4*B_3*Cs) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 3) (c04_output1 Output Hs Y End+4*B_3*Cs) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 3)).
{ unfold c04_channels;exists B_3;unfold c04_rows;repeat split;first[assumption|reflexivity|lia]. }
pose proof (all_o0c0 W ((N+1)/2) Input Zero Weights Output H N Top Cn Hs Cs Start End (12*N) (c04_u64(12*c_round_down N 4)) ((N+1)/2) (c04_u64(4*Cs-4*((N+1)/2))) Y (2*Y+2-Top) (2*Y+4-Top) (row_base Input Zero H N (2*Y-Top+0)) (row_base Input Zero H N (2*Y-Top+1)) (row_base Input Zero H N (2*Y-Top+2)) (row_base Input Zero H N (2*Y-Top+3)) (row_base Input Zero H N (2*Y-Top+4)) (Output+Hs*Y) (c04_output1 Output Hs Y End) (Weights+448*B_3) (Cn-4*B_3) (Output+Hs*Y+4*B_3*Cs) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 3) (c04_output1 Output Hs Y End+4*B_3*Cs) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 3) HChan ltac:(assumption)) as HW0.
pose proof (all_o0c1 W ((N+1)/2) Input Zero Weights Output H N Top Cn Hs Cs Start End (12*N) (c04_u64(12*c_round_down N 4)) ((N+1)/2) (c04_u64(4*Cs-4*((N+1)/2))) Y (2*Y+2-Top) (2*Y+4-Top) (row_base Input Zero H N (2*Y-Top+0)) (row_base Input Zero H N (2*Y-Top+1)) (row_base Input Zero H N (2*Y-Top+2)) (row_base Input Zero H N (2*Y-Top+3)) (row_base Input Zero H N (2*Y-Top+4)) (Output+Hs*Y) (c04_output1 Output Hs Y End) (Weights+448*B_3) (Cn-4*B_3) (Output+Hs*Y+4*B_3*Cs) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 3) (c04_output1 Output Hs Y End+4*B_3*Cs) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 3) HChan ltac:(assumption)) as HW1.
pose proof (all_o0c2 W ((N+1)/2) Input Zero Weights Output H N Top Cn Hs Cs Start End (12*N) (c04_u64(12*c_round_down N 4)) ((N+1)/2) (c04_u64(4*Cs-4*((N+1)/2))) Y (2*Y+2-Top) (2*Y+4-Top) (row_base Input Zero H N (2*Y-Top+0)) (row_base Input Zero H N (2*Y-Top+1)) (row_base Input Zero H N (2*Y-Top+2)) (row_base Input Zero H N (2*Y-Top+3)) (row_base Input Zero H N (2*Y-Top+4)) (Output+Hs*Y) (c04_output1 Output Hs Y End) (Weights+448*B_3) (Cn-4*B_3) (Output+Hs*Y+4*B_3*Cs) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 3) (c04_output1 Output Hs Y End+4*B_3*Cs) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 3) HChan ltac:(assumption)) as HW2.
pose proof (all_o0c3 W ((N+1)/2) Input Zero Weights Output H N Top Cn Hs Cs Start End (12*N) (c04_u64(12*c_round_down N 4)) ((N+1)/2) (c04_u64(4*Cs-4*((N+1)/2))) Y (2*Y+2-Top) (2*Y+4-Top) (row_base Input Zero H N (2*Y-Top+0)) (row_base Input Zero H N (2*Y-Top+1)) (row_base Input Zero H N (2*Y-Top+2)) (row_base Input Zero H N (2*Y-Top+3)) (row_base Input Zero H N (2*Y-Top+4)) (Output+Hs*Y) (c04_output1 Output Hs Y End) (Weights+448*B_3) (Cn-4*B_3) (Output+Hs*Y+4*B_3*Cs) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 3) (c04_output1 Output Hs Y End+4*B_3*Cs) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 3) HChan ltac:(assumption)) as HW3.
pose proof (all_o1c0 W ((N+1)/2) Input Zero Weights Output H N Top Cn Hs Cs Start End (12*N) (c04_u64(12*c_round_down N 4)) ((N+1)/2) (c04_u64(4*Cs-4*((N+1)/2))) Y (2*Y+2-Top) (2*Y+4-Top) (row_base Input Zero H N (2*Y-Top+0)) (row_base Input Zero H N (2*Y-Top+1)) (row_base Input Zero H N (2*Y-Top+2)) (row_base Input Zero H N (2*Y-Top+3)) (row_base Input Zero H N (2*Y-Top+4)) (Output+Hs*Y) (c04_output1 Output Hs Y End) (Weights+448*B_3) (Cn-4*B_3) (Output+Hs*Y+4*B_3*Cs) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 3) (c04_output1 Output Hs Y End+4*B_3*Cs) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 3) HChan ltac:(assumption)) as HW4.
pose proof (all_o1c1 W ((N+1)/2) Input Zero Weights Output H N Top Cn Hs Cs Start End (12*N) (c04_u64(12*c_round_down N 4)) ((N+1)/2) (c04_u64(4*Cs-4*((N+1)/2))) Y (2*Y+2-Top) (2*Y+4-Top) (row_base Input Zero H N (2*Y-Top+0)) (row_base Input Zero H N (2*Y-Top+1)) (row_base Input Zero H N (2*Y-Top+2)) (row_base Input Zero H N (2*Y-Top+3)) (row_base Input Zero H N (2*Y-Top+4)) (Output+Hs*Y) (c04_output1 Output Hs Y End) (Weights+448*B_3) (Cn-4*B_3) (Output+Hs*Y+4*B_3*Cs) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 3) (c04_output1 Output Hs Y End+4*B_3*Cs) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 3) HChan ltac:(assumption)) as HW5.
pose proof (all_o1c2 W ((N+1)/2) Input Zero Weights Output H N Top Cn Hs Cs Start End (12*N) (c04_u64(12*c_round_down N 4)) ((N+1)/2) (c04_u64(4*Cs-4*((N+1)/2))) Y (2*Y+2-Top) (2*Y+4-Top) (row_base Input Zero H N (2*Y-Top+0)) (row_base Input Zero H N (2*Y-Top+1)) (row_base Input Zero H N (2*Y-Top+2)) (row_base Input Zero H N (2*Y-Top+3)) (row_base Input Zero H N (2*Y-Top+4)) (Output+Hs*Y) (c04_output1 Output Hs Y End) (Weights+448*B_3) (Cn-4*B_3) (Output+Hs*Y+4*B_3*Cs) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 3) (c04_output1 Output Hs Y End+4*B_3*Cs) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 3) HChan ltac:(assumption)) as HW6.
pose proof (all_o1c3 W ((N+1)/2) Input Zero Weights Output H N Top Cn Hs Cs Start End (12*N) (c04_u64(12*c_round_down N 4)) ((N+1)/2) (c04_u64(4*Cs-4*((N+1)/2))) Y (2*Y+2-Top) (2*Y+4-Top) (row_base Input Zero H N (2*Y-Top+0)) (row_base Input Zero H N (2*Y-Top+1)) (row_base Input Zero H N (2*Y-Top+2)) (row_base Input Zero H N (2*Y-Top+3)) (row_base Input Zero H N (2*Y-Top+4)) (Output+Hs*Y) (c04_output1 Output Hs Y End) (Weights+448*B_3) (Cn-4*B_3) (Output+Hs*Y+4*B_3*Cs) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 3) (c04_output1 Output Hs Y End+4*B_3*Cs) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 3) HChan ltac:(assumption)) as HW7.
subst.
match goal with HH:bits32(get F ?p)=bits32 Lo |- _ => rewrite (duplicate_snapshot F p Lo HH) in * end.
match goal with HH:bits32(get F ?p)=bits32 Hi |- _ => rewrite (duplicate_snapshot F p Hi HH) in * end.
replace (sizeof(FLOAT)) with 4%Z by reflexivity.
repeat rewrite FloatArray.undef_full_empty.
Exists O0_3 B_3 (K_3+4) O0_3.
Exists (12*N) (c04_u64(12*c_round_down N 4)) ((N+1)/2) (c04_u64(4*Cs-4*((N+1)/2))) Y (2*Y+2-Top) (2*Y+4-Top) (row_base Input Zero H N (2*Y-Top+0)) (row_base Input Zero H N (2*Y-Top+1)) (row_base Input Zero H N (2*Y-Top+2)) (row_base Input Zero H N (2*Y-Top+3)) (row_base Input Zero H N (2*Y-Top+4)).
Exists (Output+Hs*Y) (c04_output1 Output Hs Y End) (Weights+448*B_3) (Cn-4*B_3) (Output+Hs*Y+4*B_3*Cs) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (Output+Hs*Y+4*B_3*Cs) Cs (Cn-4*B_3) 3) (c04_output1 Output Hs Y End+4*B_3*Cs) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 1) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 2) (c04_channel (c04_output1 Output Hs Y End+4*B_3*Cs) Cs (Cn-4*B_3) 3).
replace (Cn-(Cn-4*B_3)) with (4*B_3) by ring.
andp_assoc_change.
repeat match goal with |- ?pre |-- “ ?q ” && ?post => apply (coq_prop_andp_right q post pre);[|first[assumption|reflexivity|scalar_arithmetic]] end.
entailer_with ltac:(first[assumption|reflexivity|lia]).
all: try (unfold unsigned_last_nbits,c04_u64;normalize_polynomial_mod).
all: try (f_equal;ring).
all: try match goal with |- output_window ?ww (?pp+2*4) ?nn =>
 change (output_window ww (pp+8) nn);apply output_window_step_two;[lia|assumption] end.
all: try match goal with |- ?rr<=2*((?rr+1)/2) =>
 let HR:=fresh in pose proof (width_remaining_bound rr ltac:(lia)) as HR;
 repeat rewrite Z.quot_div_nonneg in HR by lia;exact HR end.
all: match goal with |- ?G => idtac "REMAINING" G end.
Qed.
Print Assumptions checked.
