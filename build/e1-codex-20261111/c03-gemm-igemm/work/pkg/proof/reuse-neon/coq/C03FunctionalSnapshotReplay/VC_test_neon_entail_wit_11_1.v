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
From C03PartialWitness Require Import PartialLoadWitness.
Require Import PackedGeometry GroupGeometry.
Lemma proof_of_test_neon_entail_wit_11_1:test_neon_entail_wit_11_1.
Proof. unfold test_neon_entail_wit_11_1;right;intros;repeat rewrite sizeof_float in *;qcp_zero_normalize;assert(HK:0<=(Z.quot KC0 4)) by (apply Z.quot_pos;lia);assert(HB:0<=(Z.quot(N0-nc)8)<GemmModel.panel_count N0) by (unfold GemmModel.panel_count;rewrite <-(Z.quot_div_nonneg (N0+7) 8) by lia;apply active_panel_C;lia);assert(HBP:8*(Z.quot(N0-nc)8)=(N0-nc)) by (pose proof(Z.quot_rem (N0-nc) 8 ltac:(lia));lia);assert(HP0:0<=0<GemmModel.panel_count N0) by (unfold GemmModel.panel_count;split;[lia|apply Z.div_str_pos;lia]);pose proof(partial_load_witness 0 (Znth 0 M0 0) (sublist 0 (Znth 0 M0 0) W) ltac:(lia)) as HL0;pose proof(partial_load_witness 4 (Znth 0 M0 0) (sublist 0 (Znth 0 M0 0) W) ltac:(lia)) as HL4;pose proof(packed_bias_vec N0 (Z.quot KC0 4) (Z.quot(N0-nc)8) 0 (row_data MR0 0 A) W M0 R_3 ltac:(lia) HK HB ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HC00;replace(8*(Z.quot(N0-nc)8)+0) with((N0-nc)+0) in HC00 by lia;pose proof(packed_bias_vec N0 (Z.quot KC0 4) 0 0 (row_data MR0 0 A) W M0 (n_vld1q_f32(win_get 0 4 (sublist 0 (Znth 0 M0 0) W))) ltac:(lia) HK HP0 ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HI00;pose proof(packed_bias_vec N0 (Z.quot KC0 4) (Z.quot(N0-nc)8) 4 (row_data MR0 0 A) W M0 R_4 ltac:(lia) HK HB ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HC04;replace(8*(Z.quot(N0-nc)8)+4) with((N0-nc)+4) in HC04 by lia;pose proof(packed_bias_vec N0 (Z.quot KC0 4) 0 4 (row_data MR0 0 A) W M0 (n_vld1q_f32(win_get 4 4 (sublist 0 (Znth 0 M0 0) W))) ltac:(lia) HK HP0 ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HI04;pose proof(packed_bias_vec N0 (Z.quot KC0 4) (Z.quot(N0-nc)8) 0 (row_data MR0 1 A) W M0 R_3 ltac:(lia) HK HB ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HC10;replace(8*(Z.quot(N0-nc)8)+0) with((N0-nc)+0) in HC10 by lia;pose proof(packed_bias_vec N0 (Z.quot KC0 4) 0 0 (row_data MR0 1 A) W M0 (n_vld1q_f32(win_get 0 4 (sublist 0 (Znth 0 M0 0) W))) ltac:(lia) HK HP0 ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HI10;pose proof(packed_bias_vec N0 (Z.quot KC0 4) (Z.quot(N0-nc)8) 4 (row_data MR0 1 A) W M0 R_4 ltac:(lia) HK HB ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HC14;replace(8*(Z.quot(N0-nc)8)+4) with((N0-nc)+4) in HC14 by lia;pose proof(packed_bias_vec N0 (Z.quot KC0 4) 0 4 (row_data MR0 1 A) W M0 (n_vld1q_f32(win_get 4 4 (sublist 0 (Znth 0 M0 0) W))) ltac:(lia) HK HP0 ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HI14;pose proof(packed_bias_vec N0 (Z.quot KC0 4) (Z.quot(N0-nc)8) 0 (row_data MR0 2 A) W M0 R_3 ltac:(lia) HK HB ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HC20;replace(8*(Z.quot(N0-nc)8)+0) with((N0-nc)+0) in HC20 by lia;pose proof(packed_bias_vec N0 (Z.quot KC0 4) 0 0 (row_data MR0 2 A) W M0 (n_vld1q_f32(win_get 0 4 (sublist 0 (Znth 0 M0 0) W))) ltac:(lia) HK HP0 ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HI20;pose proof(packed_bias_vec N0 (Z.quot KC0 4) (Z.quot(N0-nc)8) 4 (row_data MR0 2 A) W M0 R_4 ltac:(lia) HK HB ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HC24;replace(8*(Z.quot(N0-nc)8)+4) with((N0-nc)+4) in HC24 by lia;pose proof(packed_bias_vec N0 (Z.quot KC0 4) 0 4 (row_data MR0 2 A) W M0 (n_vld1q_f32(win_get 4 4 (sublist 0 (Znth 0 M0 0) W))) ltac:(lia) HK HP0 ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HI24;pose proof(packed_bias_vec N0 (Z.quot KC0 4) (Z.quot(N0-nc)8) 0 (row_data MR0 3 A) W M0 R_3 ltac:(lia) HK HB ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HC30;replace(8*(Z.quot(N0-nc)8)+0) with((N0-nc)+0) in HC30 by lia;pose proof(packed_bias_vec N0 (Z.quot KC0 4) 0 0 (row_data MR0 3 A) W M0 (n_vld1q_f32(win_get 0 4 (sublist 0 (Znth 0 M0 0) W))) ltac:(lia) HK HP0 ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HI30;pose proof(packed_bias_vec N0 (Z.quot KC0 4) (Z.quot(N0-nc)8) 4 (row_data MR0 3 A) W M0 R_4 ltac:(lia) HK HB ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HC34;replace(8*(Z.quot(N0-nc)8)+4) with((N0-nc)+4) in HC34 by lia;pose proof(packed_bias_vec N0 (Z.quot KC0 4) 0 4 (row_data MR0 3 A) W M0 (n_vld1q_f32(win_get 4 4 (sublist 0 (Znth 0 M0 0) W))) ltac:(lia) HK HP0 ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as HI34;pose proof(group_count_positive_C N0 KC0 ltac:(lia) ltac:(lia)) as HG;pose proof(defined_prefix_bounds N0 (Z.quot KC0 4) W M0 0 ltac:(lia) HK ltac:(unfold group_count;split;lia) ltac:(assumption)) as HMFirst;Exists (n_vld1q_f32(win_get 0 4 (sublist 0 (Znth 0 M0 0) W)));Exists (n_vld1q_f32(win_get 4 4 (sublist 0 (Znth 0 M0 0) W)));qcp_zero_normalize;repeat rewrite FloatArray.undef_full_empty in *;repeat rewrite sepcon_emp_equiv;unfold derivable1,andp,coq_prop;intros;repeat match goal with H : _ /\ _ |- _ => destruct H end;repeat first[assumption|reflexivity|apply conj|solve[unfold cursor_state;right;qcp_zero_normalize;repeat first[assumption|reflexivity|apply conj];lia]];first[lia|ring]. Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_entail_wit_11_1.
