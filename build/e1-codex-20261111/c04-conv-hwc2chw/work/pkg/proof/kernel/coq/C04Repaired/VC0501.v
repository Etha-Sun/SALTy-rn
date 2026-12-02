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

From C04Actual Require Import AddressFacts ControlFacts ResourceTactics ArithmeticTactics ResourceFlow ChannelFacts.
Local Opaque n_vld1q_f32_mix_rel n_vfmaq_laneq_f32_rel.
Definition test_neon_entail_wit_3_4 := 
forall (params_pre: Z) (output_channel_stride_pre: Z) (output_height_stride_pre: Z) (output_channels_pre: Z) (input_padding_top_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (output_y_end_pre: Z) (output_y_start_pre: Z) (input_width_pre: Z) (input_height_pre: Z) (Hi: fp32) (Lo: fp32) (Params: Z) (Cs: Z) (Hs: Z) (Cn: Z) (Top: Z) (Output: Z) (Weights: Z) (Zero: Z) (Input: Z) (End: Z) (Start: Z) (N: Z) (H: Z) (W: (@list Z)) (O: OutState) (F: ROMap) (OC_2: OutState) (G0: Z) (G1: Z) (G2: Z) (G3: Z) (G4: Z) (G5: Z) (G6: Z) (G7: Z) (G8: Z) (G9: Z) (G10: Z) (G11: Z) (G12: Z) (G13: Z) (PreH1 : (output_channels_pre >= 4)) (PreH2 : (output_channels_pre > 2)) (PreH3 : (output_channels_pre >= 2)) (PreH4 : (input_height_pre = H)) (PreH5 : (input_width_pre = N)) (PreH6 : (output_y_start_pre = Start)) (PreH7 : (output_y_end_pre = End)) (PreH8 : (input_pre = Input)) (PreH9 : (zero_pre = Zero)) (PreH10 : (weights_pre = Weights)) (PreH11 : (output_pre = Output)) (PreH12 : (input_padding_top_pre = Top)) (PreH13 : (output_channels_pre = Cn)) (PreH14 : (output_height_stride_pre = Hs)) (PreH15 : (output_channel_stride_pre = Cs)) (PreH16 : (params_pre = Params)) (PreH17 : (input_domain F Input Zero Weights Params H N Top Start End Cn )) (PreH18 : (output_layout Output Hs Cs H N Cn End )) (PreH19 : (output_owned W Output Hs Cs Cn Start End ((N + 1 ) ÷ 2 ) )) (PreH20 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH21 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH22 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 (Lo)))) (PreH23 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 (Hi)))) (PreH24 : (0 < H)) (PreH25 : (0 < N)) (PreH26 : (0 < Cn)) (PreH27 : (0 <= Top)) (PreH28 : (Top <= 1)) (PreH29 : (0 <= Start)) (PreH30 : (Start < End)) (PreH31 : (c04_rows Input Zero Weights Output H N Top Cn Hs Cs Start End G0 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 )) (PreH32 : (c04_progress F O OC_2 Input Zero Weights Output H N Top Cn Hs Cs Start End G4 0 Lo Hi )) (PreH33 : (prefix_frame O OC_2 Output Hs Cs Cn Start End G4 0 ((N + 1 ) ÷ 2 ) )) ,
  (ro_data F )
  **  (out_data W OC_2 )
  **  (UIntArray.full &(( &( "vmin" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1)))))) )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1)))))) )
|--
  (EX (OC: OutState) ,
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
  &&  “ (c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End G0 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 weights_pre output_channels_pre G12 (unsigned_last_nbits (((unsigned_last_nbits (G12) (64)) + output_channel_stride_pre )) (64)) (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G12) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G12) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) G13 (unsigned_last_nbits (((unsigned_last_nbits (G13) (64)) + output_channel_stride_pre )) (64)) (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G13) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G13) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) ) ” 
  &&  “ (output_window W G12 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W (unsigned_last_nbits (((unsigned_last_nbits (G12) (64)) + output_channel_stride_pre )) (64)) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G12) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G12) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G13 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W (unsigned_last_nbits (((unsigned_last_nbits (G13) (64)) + output_channel_stride_pre )) (64)) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G13) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G13) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (N < 4) ” 
  &&  “ (c04_progress F O OC Input Zero Weights Output H N Top Cn Hs Cs Start End G4 (Cn - output_channels_pre ) Lo Hi ) ” 
  &&  “ (prefix_frame O OC Output Hs Cs Cn Start End G4 (Cn - output_channels_pre ) ((N + 1 ) ÷ 2 ) ) ”
  &&  (ro_data F )
  **  (out_data W OC )
  **  (UIntArray.full &(( &( "vmin" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1)))))) )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1)))))) ))
  ||
  (EX (OC: OutState) ,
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
  &&  “ (c04_channels Input Zero Weights Output H N Top Cn Hs Cs Start End G0 G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 weights_pre output_channels_pre G12 (unsigned_last_nbits (((unsigned_last_nbits (G12) (64)) + output_channel_stride_pre )) (64)) (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G12) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G12) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) G13 (unsigned_last_nbits (((unsigned_last_nbits (G13) (64)) + output_channel_stride_pre )) (64)) (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G13) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G13) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) ) ” 
  &&  “ (output_window W G12 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W (unsigned_last_nbits (((unsigned_last_nbits (G12) (64)) + output_channel_stride_pre )) (64)) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G12) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G12) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W G13 ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W (unsigned_last_nbits (((unsigned_last_nbits (G13) (64)) + output_channel_stride_pre )) (64)) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G13) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (output_window W (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (G13) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) + output_channel_stride_pre )) (64)) ((N + 1 ) ÷ 2 ) ) ” 
  &&  “ (2 <= ((N + 1 ) ÷ 2 )) ” 
  &&  “ (c04_progress F O OC Input Zero Weights Output H N Top Cn Hs Cs Start End G4 (Cn - output_channels_pre ) Lo Hi ) ” 
  &&  “ (prefix_frame O OC Output Hs Cs Cn Start End G4 (Cn - output_channels_pre ) ((N + 1 ) ÷ 2 ) ) ”
  &&  (ro_data F )
  **  (out_data W OC )
  **  (UIntArray.full &(( &( "vmin" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (1)))))) )
  **  (UIntArray.full &(( &( "vmax" ) )->ₛ "s") 4 (n_vld1q_dup_f32 ((win_get (0) (1) ((snapshot (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) (1)))))) ))
.


Lemma checked : test_neon_entail_wit_3_4.
Proof.
unfold test_neon_entail_wit_3_4; intros.
subst output_channels_pre;try subst weights_pre;try subst output_pre;try subst input_pre;try subst zero_pre;try subst params_pre;try subst input_height_pre;try subst input_width_pre;try subst output_y_start_pre;try subst output_y_end_pre;try subst input_padding_top_pre;try subst output_height_stride_pre;try subst output_channel_stride_pre.
repeat rewrite Z.quot_div_nonneg in * by lia.
assert (HB : forall j, 0<=j<Cn ->
 0<=G12+j*Cs<2^64 /\ 0<=G13+j*Cs<2^64).
{ intros j Hj.
 match goal with HR:c04_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
  let Hr:=fresh in pose proof HR as Hr; unfold c04_rows in Hr; decompose [and] Hr; clear Hr
 end.
 split.
 - match goal with HE:G12=Output+Hs*G4 |- _ => rewrite HE end.
   eapply channel_address_range; eassumption || lia.
 - match goal with HE:G13=c04_output1 Output Hs G4 End |- _ => rewrite HE end.
   eapply channel_address1_range; eassumption || lia.
}
try (assert (HJ:0<=0<Cn) by lia; pose proof (HB 0 HJ) as HH; destruct HH; clear HJ).
try (assert (HJ:0<=1<Cn) by lia; pose proof (HB 1 HJ) as HH; destruct HH; clear HJ).
try (assert (HJ:0<=2<Cn) by lia; pose proof (HB 2 HJ) as HH; destruct HH; clear HJ).
try (assert (HJ:0<=3<Cn) by lia; pose proof (HB 3 HJ) as HH; destruct HH; clear HJ).
repeat match goal with |- context[unsigned_last_nbits ?x 64] =>
 let HE:=fresh in assert (HE:unsigned_last_nbits x 64=x) by (apply unsigned_last_nbits_eq;lia);
 rewrite HE; clear HE
end.
match goal with |- ?pre |-- ?post =>
 match post with context[c04_channels ?i ?zero ?w ?out ?h ?n ?top ?cn ?hs ?cs ?start ?finish ?a0 ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 ?a13 ?ww ?c ?o0 ?o1 ?o2 ?o3 ?p0 ?p1 ?p2 ?p3] =>
 assert (HC:c04_channels i zero w out h n top cn hs cs start finish a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 ww c o0 o1 o2 o3 p0 p1 p2 p3) by
 (unfold c04_channels; exists 0; split; [assumption|];
 unfold c04_channel; repeat split; try lia;
 repeat first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]; ring)
 end end.
replace (Cn-Cn) with 0 by ring.
destruct (Z.ltb_spec N 4); [Left|Right]; Exists OC_2;
 andp_assoc_change;
 repeat match goal with |- ?pre |-- “ ?q ” && ?post =>
 apply (coq_prop_andp_right q post pre); [| first [assumption | reflexivity | scalar_arithmetic
 | eapply all_o0c0; [exact HC|eassumption]
 | eapply all_o0c1; [exact HC|eassumption]
 | eapply all_o0c2; [exact HC|eassumption]
 | eapply all_o0c3; [exact HC|eassumption]
 | eapply all_o1c0; [exact HC|eassumption]
 | eapply all_o1c1; [exact HC|eassumption]
 | eapply all_o1c2; [exact HC|eassumption]
 | eapply all_o1c3; [exact HC|eassumption]]]
 end;
 entailer_with ltac:(first [assumption|reflexivity|lia]).
all: match goal with |- ?G => idtac "REMAINING" G end.
Qed.
Print Assumptions checked.
