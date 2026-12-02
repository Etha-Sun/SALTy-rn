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
From C03TailOffsets Require Import TailOffsets.
Lemma proof_of_test_neon_entail_wit_9_2:test_neon_entail_wit_9_2.
Proof. unfold test_neon_entail_wit_9_2;right;intros;repeat rewrite sizeof_float in *;qcp_zero_normalize;pose proof(offset2_zero nc ltac:(lia) ltac:(assumption)) as HO;pose proof(low_result_vec N0 (Z.quot KC0 4) ((N0-nc)+4*Z.quot nc 4) (row_data MR0 0 A) W V0_2 lo hi ltac:(assumption)) as HV0;replace ((N0-nc)+4*Z.quot nc 4) with ((N0-nc)+2*Z.quot nc 2) in HV0 by lia;pose proof(low_result_vec N0 (Z.quot KC0 4) ((N0-nc)+4*Z.quot nc 4) (row_data MR0 1 A) W V2_2 lo hi ltac:(assumption)) as HV1;replace ((N0-nc)+4*Z.quot nc 4) with ((N0-nc)+2*Z.quot nc 2) in HV1 by lia;pose proof(low_result_vec N0 (Z.quot KC0 4) ((N0-nc)+4*Z.quot nc 4) (row_data MR0 2 A) W V4_2 lo hi ltac:(assumption)) as HV2;replace ((N0-nc)+4*Z.quot nc 4) with ((N0-nc)+2*Z.quot nc 2) in HV2 by lia;pose proof(low_result_vec N0 (Z.quot KC0 4) ((N0-nc)+4*Z.quot nc 4) (row_data MR0 3 A) W V6_2 lo hi ltac:(assumption)) as HV3;replace ((N0-nc)+4*Z.quot nc 4) with ((N0-nc)+2*Z.quot nc 2) in HV3 by lia;unfold derivable1,andp,coq_prop;intros;repeat match goal with H : _ /\ _ |- _ => destruct H end;repeat first[assumption|reflexivity|apply conj];lia. Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_entail_wit_9_2.
