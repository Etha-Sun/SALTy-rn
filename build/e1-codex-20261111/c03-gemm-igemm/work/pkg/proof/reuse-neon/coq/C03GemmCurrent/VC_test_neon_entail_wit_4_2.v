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

Require Import C03ActualNeon.unit_goal C03ActualNeon.Layouts C03ZeroNormalize.ZeroNormalize C03FastInt.IntegerNormalization C03GemmCurrent.MixedViews.
Ltac pure_checked ::= unfold derivable1,andp,coq_prop;intros;repeat first[assumption|reflexivity|apply conj];first[lia|nia].
Ltac mixed_views := repeat first[
 multimatch goal with |- ?P |-- ?Q =>
  multimatch Q with context[FloatArray.mixed_full ?p ?n (some_pre ?l ?u)] =>
   multimatch P with context[FloatArray.full p ?m l] =>
    sep_apply (full_undef_as_mixed p m u n l ltac:(lia) ltac:(lia)) end end end
 |multimatch goal with |- ?P |-- ?Q =>
   multimatch P with context[FloatArray.mixed_full ?p ?n (some_pre ?l ?u)] =>
    multimatch Q with context[FloatArray.full p ?m l] =>
     sep_apply (mixed_as_full_undef p m u n l ltac:(lia) ltac:(lia)) end end end].
Lemma proof_of_test_neon_entail_wit_4_2:C03ActualNeon.unit_goal.test_neon_entail_wit_4_2.
Proof.  unfold C03ActualNeon.unit_goal.test_neon_entail_wit_4_2;right;intros;repeat rewrite sizeof_float in *;qcp_zero_normalize;assert(HE:k=0) by assumption;rewrite HE in *;repeat rewrite Z.sub_0_r in *;pose proof(byte_delta_C KC0 0 ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(reflexivity)) as HBytes;rewrite Z.sub_0_r in HBytes;unfold derivable1,andp,coq_prop;intros;repeat match goal with H : _ /\ _ |- _ => destruct H end;repeat first[assumption|reflexivity|apply conj];try solve[lia|ring];apply weight_done_advance;assumption.  Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_entail_wit_4_2.
