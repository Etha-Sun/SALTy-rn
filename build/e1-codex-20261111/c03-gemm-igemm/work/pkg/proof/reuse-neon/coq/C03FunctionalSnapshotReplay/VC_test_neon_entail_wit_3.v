Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From C03GemmFunctionalSnapshot Require Import unit_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.KernelSpec C03Gemm.CursorModel C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress VektoRvv.RvvModel.
Local Open Scope sac.


From C03GemmFunctionalSnapshot Require Import Layouts.
From C03FastFrame Require Import FastFrame.
From C03FastInt Require Import IntegerNormalization.
From C03ArrayForget Require Import ArrayForget.
Ltac normalize_register_addresses :=
 repeat multimatch goal with
 | |-context[RE_const (eval_addr_expr ?R) ?T] =>
   progress rewrite (eval_addr R T)
 end.


Ltac only_pure Q := lazymatch Q with
 | coq_prop _ => idtac
 | andp ?A ?B => only_pure A;only_pure B end.
Ltac pure_checked := unfold derivable1,andp,coq_prop;intros;
 repeat first[assumption|reflexivity|apply conj];lia.
Ltac cancel_checked := forget_arrays_checked;opaque_leaves;sepcon_assoc_change;fast_cancel.
Ltac structural_checked := lazymatch goal with |- _ |-- ?Q => first[
 only_pure Q;pure_checked
 |repeat progress rewrite <-logic_equiv_andp_assoc;
 apply _derivable1_andp_intros;[pure_checked|cancel_checked]
 |cancel_checked] end.
From C03ZeroNormalize Require Import ZeroNormalize.
From C03FunctionalJoins Require Import ZeroPlus.
Require Import PackedLoad GroupContext.
From C03FmaSupport Require Import InputBroadcastTotal.
From C03StepParityTwo Require Import StepGeometryParity.
Require Import PackedGeometry GroupGeometry.
From C03PackedAdvance Require Import PackedAdvance.
Lemma proof_of_test_neon_entail_wit_3:test_neon_entail_wit_3.
Proof. unfold test_neon_entail_wit_3;right;intros;repeat rewrite sizeof_float in *;qcp_zero_normalize;pose proof(step_depth_parity_C KC0 k ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as [HD [HU [HS [HPAR HREM]]]];assert(HK:0<=(Z.quot KC0 4)) by (apply Z.quot_pos;lia);assert(HB:0<=(Z.quot(N0-nc)8)<GemmModel.panel_count N0) by (unfold GemmModel.panel_count;rewrite <-(Z.quot_div_nonneg (N0+7) 8) by lia;apply active_panel_C;assumption);assert(HBP:8*(Z.quot(N0-nc)8)=(N0-nc)) by (pose proof(Z.quot_rem (N0-nc) 8 ltac:(lia));lia);replace (a0-AB0) with (KC0-k) in * by lia;replace (a1-AB1) with (KC0-k) in * by lia;replace (a2-AB2) with (KC0-k) in * by lia;replace (a3-AB3) with (KC0-k) in * by lia;pose proof(packed_weight_vec N0 (Z.quot KC0 4) (Z.quot(N0-nc)8) (Z.quot(KC0-k)4) 0 W M0 R_3 ltac:(lia) HK HB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HW00;replace (8*(Z.quot(N0-nc)8)+0) with ((N0-nc)+0) in HW00 by lia;pose proof(packed_weight_vec N0 (Z.quot KC0 4) (Z.quot(N0-nc)8) (Z.quot(KC0-k)4) 4 W M0 R_4 ltac:(lia) HK HB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HW04;replace (8*(Z.quot(N0-nc)8)+4) with ((N0-nc)+4) in HW04 by lia;replace ((Z.quot(N0-nc)8)*((Z.quot KC0 4)+1)+1+(Z.quot(KC0-k)4)+1) with ((Z.quot(N0-nc)8)*((Z.quot KC0 4)+1)+1+((Z.quot(KC0-k)4)+1)) in * by ring;pose proof(packed_weight_vec N0 (Z.quot KC0 4) (Z.quot(N0-nc)8) ((Z.quot(KC0-k)4)+1) 0 W M0 R_5 ltac:(lia) HK HB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HW10;replace (8*(Z.quot(N0-nc)8)+0) with ((N0-nc)+0) in HW10 by lia;replace ((Z.quot(N0-nc)8)*((Z.quot KC0 4)+1)+1+(Z.quot(KC0-k)4)+1) with ((Z.quot(N0-nc)8)*((Z.quot KC0 4)+1)+1+((Z.quot(KC0-k)4)+1)) in * by ring;pose proof(packed_weight_vec N0 (Z.quot KC0 4) (Z.quot(N0-nc)8) ((Z.quot(KC0-k)4)+1) 4 W M0 R_6 ltac:(lia) HK HB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HW14;replace (8*(Z.quot(N0-nc)8)+4) with ((N0-nc)+4) in HW14 by lia;qcp_zero_normalize;pose proof(loaded_pair_broadcast_total (row_data MR0 0 A) (Z.quot(KC0-k)4) 0 HD ltac:(lia)) as HX00;pose proof(loaded_pair_broadcast_total (row_data MR0 0 A) (Z.quot(KC0-k)4) 1 HD ltac:(lia)) as HX01;rewrite Z.add_0_r in HX00;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) (N0-nc) (row_data MR0 0 A) W V0_2 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 0 A))) 0) R_3 R_7 HD ltac:(assumption) HX00 HW00 ltac:(assumption)) as HF000;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) ((Z.quot(KC0-k)4)+1) (N0-nc) (row_data MR0 0 A) W R_7 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 0 A))) 1) R_5 R_15 ltac:(lia) HF000 HX01 HW10 ltac:(assumption)) as HF001;replace ((Z.quot(KC0-k)4)+1+1) with (Z.quot(KC0-(k-8))4) in HF001 by lia;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) ((N0-nc)+4) (row_data MR0 0 A) W V1_2 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 0 A))) 0) R_4 R_11 HD ltac:(assumption) HX00 HW04 ltac:(assumption)) as HF010;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) ((Z.quot(KC0-k)4)+1) ((N0-nc)+4) (row_data MR0 0 A) W R_11 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 0 A))) 1) R_6 R_19 ltac:(lia) HF010 HX01 HW14 ltac:(assumption)) as HF011;replace ((Z.quot(KC0-k)4)+1+1) with (Z.quot(KC0-(k-8))4) in HF011 by lia;pose proof(loaded_pair_broadcast_total (row_data MR0 1 A) (Z.quot(KC0-k)4) 0 HD ltac:(lia)) as HX10;pose proof(loaded_pair_broadcast_total (row_data MR0 1 A) (Z.quot(KC0-k)4) 1 HD ltac:(lia)) as HX11;rewrite Z.add_0_r in HX10;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) (N0-nc) (row_data MR0 1 A) W V2_2 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 1 A))) 0) R_3 R_8 HD ltac:(assumption) HX10 HW00 ltac:(assumption)) as HF100;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) ((Z.quot(KC0-k)4)+1) (N0-nc) (row_data MR0 1 A) W R_8 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 1 A))) 1) R_5 R_16 ltac:(lia) HF100 HX11 HW10 ltac:(assumption)) as HF101;replace ((Z.quot(KC0-k)4)+1+1) with (Z.quot(KC0-(k-8))4) in HF101 by lia;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) ((N0-nc)+4) (row_data MR0 1 A) W V3_2 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 1 A))) 0) R_4 R_12 HD ltac:(assumption) HX10 HW04 ltac:(assumption)) as HF110;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) ((Z.quot(KC0-k)4)+1) ((N0-nc)+4) (row_data MR0 1 A) W R_12 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 1 A))) 1) R_6 R_20 ltac:(lia) HF110 HX11 HW14 ltac:(assumption)) as HF111;replace ((Z.quot(KC0-k)4)+1+1) with (Z.quot(KC0-(k-8))4) in HF111 by lia;pose proof(loaded_pair_broadcast_total (row_data MR0 2 A) (Z.quot(KC0-k)4) 0 HD ltac:(lia)) as HX20;pose proof(loaded_pair_broadcast_total (row_data MR0 2 A) (Z.quot(KC0-k)4) 1 HD ltac:(lia)) as HX21;rewrite Z.add_0_r in HX20;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) (N0-nc) (row_data MR0 2 A) W V4_2 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 2 A))) 0) R_3 R_9 HD ltac:(assumption) HX20 HW00 ltac:(assumption)) as HF200;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) ((Z.quot(KC0-k)4)+1) (N0-nc) (row_data MR0 2 A) W R_9 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 2 A))) 1) R_5 R_17 ltac:(lia) HF200 HX21 HW10 ltac:(assumption)) as HF201;replace ((Z.quot(KC0-k)4)+1+1) with (Z.quot(KC0-(k-8))4) in HF201 by lia;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) ((N0-nc)+4) (row_data MR0 2 A) W V5_2 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 2 A))) 0) R_4 R_13 HD ltac:(assumption) HX20 HW04 ltac:(assumption)) as HF210;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) ((Z.quot(KC0-k)4)+1) ((N0-nc)+4) (row_data MR0 2 A) W R_13 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 2 A))) 1) R_6 R_21 ltac:(lia) HF210 HX21 HW14 ltac:(assumption)) as HF211;replace ((Z.quot(KC0-k)4)+1+1) with (Z.quot(KC0-(k-8))4) in HF211 by lia;pose proof(loaded_pair_broadcast_total (row_data MR0 3 A) (Z.quot(KC0-k)4) 0 HD ltac:(lia)) as HX30;pose proof(loaded_pair_broadcast_total (row_data MR0 3 A) (Z.quot(KC0-k)4) 1 HD ltac:(lia)) as HX31;rewrite Z.add_0_r in HX30;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) (N0-nc) (row_data MR0 3 A) W V6_2 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 3 A))) 0) R_3 R_10 HD ltac:(assumption) HX30 HW00 ltac:(assumption)) as HF300;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) ((Z.quot(KC0-k)4)+1) (N0-nc) (row_data MR0 3 A) W R_10 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 3 A))) 1) R_5 R_18 ltac:(lia) HF300 HX31 HW10 ltac:(assumption)) as HF301;replace ((Z.quot(KC0-k)4)+1+1) with (Z.quot(KC0-(k-8))4) in HF301 by lia;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) ((N0-nc)+4) (row_data MR0 3 A) W V7_2 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 3 A))) 0) R_4 R_14 HD ltac:(assumption) HX30 HW04 ltac:(assumption)) as HF310;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) ((Z.quot(KC0-k)4)+1) ((N0-nc)+4) (row_data MR0 3 A) W R_14 (n_vdupq_lane_f32(n_vld1_f32(win_get (Z.quot(KC0-k)4) 2 (row_data MR0 3 A))) 1) R_6 R_22 ltac:(lia) HF310 HX31 HW14 ltac:(assumption)) as HF311;replace ((Z.quot(KC0-k)4)+1+1) with (Z.quot(KC0-(k-8))4) in HF311 by lia;unfold derivable1,andp,coq_prop;intros;repeat match goal with H : _ /\ _ |- _ => destruct H end;repeat first[assumption|reflexivity|apply conj];try solve[lia|ring];apply weight_pair_advance;apply byte_delta_C;scalar_premise. Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_entail_wit_3.
