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
From C03TailGeometry Require Import TailGeometry.
Lemma proof_of_test_neon_entail_wit_4_1:test_neon_entail_wit_4_1.
Proof. unfold test_neon_entail_wit_4_1;right;intros;repeat rewrite sizeof_float in *;qcp_zero_normalize;pose proof(depth_tail_C KC0 k ltac:(assumption) ltac:(lia) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)) as [HE4 HDE];pose proof(depth_cursor_C KC0 k 1 ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(lia)) as [HD [HU HBytes]];assert(HK:0<=(Z.quot KC0 4)) by (apply Z.quot_pos;lia);assert(HB:0<=(Z.quot(N0-nc)8)<GemmModel.panel_count N0) by (unfold GemmModel.panel_count;rewrite <-(Z.quot_div_nonneg (N0+7) 8) by lia;apply active_panel_C;assumption);assert(HBP:8*(Z.quot(N0-nc)8)=(N0-nc)) by (pose proof(Z.quot_rem (N0-nc) 8 ltac:(lia));lia);replace(a0-AB0) with(KC0-k) in * by lia;replace(a1-AB1) with(KC0-k) in * by lia;replace(a2-AB2) with(KC0-k) in * by lia;replace(a3-AB3) with(KC0-k) in * by lia;pose proof(packed_weight_vec N0 (Z.quot KC0 4) (Z.quot(N0-nc)8) (Z.quot(KC0-k)4) 0 W M0 R_3 ltac:(lia) HK HB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HW0;replace(8*(Z.quot(N0-nc)8)+0) with((N0-nc)+0) in HW0 by lia;pose proof(packed_weight_vec N0 (Z.quot KC0 4) (Z.quot(N0-nc)8) (Z.quot(KC0-k)4) 4 W M0 R_4 ltac:(lia) HK HB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HW4;replace(8*(Z.quot(N0-nc)8)+4) with((N0-nc)+4) in HW4 by lia;qcp_zero_normalize;pose proof(loaded_single_broadcast_total (row_data MR0 0 A) (Z.quot(KC0-k)4) HD) as HX0;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) (N0-nc) (row_data MR0 0 A) W V0_2 (n_vld1q_dup_f32(win_get (Z.quot(KC0-k)4) 1 (row_data MR0 0 A))) R_3 R_5 HD ltac:(assumption) HX0 HW0 ltac:(assumption)) as HF00;rewrite HDE in HF00;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) ((N0-nc)+4) (row_data MR0 0 A) W V1_2 (n_vld1q_dup_f32(win_get (Z.quot(KC0-k)4) 1 (row_data MR0 0 A))) R_4 R_9 HD ltac:(assumption) HX0 HW4 ltac:(assumption)) as HF01;rewrite HDE in HF01;pose proof(loaded_single_broadcast_total (row_data MR0 1 A) (Z.quot(KC0-k)4) HD) as HX1;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) (N0-nc) (row_data MR0 1 A) W V2_2 (n_vld1q_dup_f32(win_get (Z.quot(KC0-k)4) 1 (row_data MR0 1 A))) R_3 R_6 HD ltac:(assumption) HX1 HW0 ltac:(assumption)) as HF10;rewrite HDE in HF10;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) ((N0-nc)+4) (row_data MR0 1 A) W V3_2 (n_vld1q_dup_f32(win_get (Z.quot(KC0-k)4) 1 (row_data MR0 1 A))) R_4 R_10 HD ltac:(assumption) HX1 HW4 ltac:(assumption)) as HF11;rewrite HDE in HF11;pose proof(loaded_single_broadcast_total (row_data MR0 2 A) (Z.quot(KC0-k)4) HD) as HX2;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) (N0-nc) (row_data MR0 2 A) W V4_2 (n_vld1q_dup_f32(win_get (Z.quot(KC0-k)4) 1 (row_data MR0 2 A))) R_3 R_7 HD ltac:(assumption) HX2 HW0 ltac:(assumption)) as HF20;rewrite HDE in HF20;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) ((N0-nc)+4) (row_data MR0 2 A) W V5_2 (n_vld1q_dup_f32(win_get (Z.quot(KC0-k)4) 1 (row_data MR0 2 A))) R_4 R_11 HD ltac:(assumption) HX2 HW4 ltac:(assumption)) as HF21;rewrite HDE in HF21;pose proof(loaded_single_broadcast_total (row_data MR0 3 A) (Z.quot(KC0-k)4) HD) as HX3;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) (N0-nc) (row_data MR0 3 A) W V6_2 (n_vld1q_dup_f32(win_get (Z.quot(KC0-k)4) 1 (row_data MR0 3 A))) R_3 R_8 HD ltac:(assumption) HX3 HW0 ltac:(assumption)) as HF30;rewrite HDE in HF30;pose proof(vfma_acc_vec N0 (Z.quot KC0 4) (Z.quot(KC0-k)4) ((N0-nc)+4) (row_data MR0 3 A) W V7_2 (n_vld1q_dup_f32(win_get (Z.quot(KC0-k)4) 1 (row_data MR0 3 A))) R_4 R_12 HD ltac:(assumption) HX3 HW4 ltac:(assumption)) as HF31;rewrite HDE in HF31;unfold derivable1,andp,coq_prop;intros;repeat match goal with H : _ /\ _ |- _ => destruct H end;repeat first[assumption|reflexivity|apply conj];try solve[lia|ring];apply weight_tail_advance;assumption. Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_entail_wit_4_1.
