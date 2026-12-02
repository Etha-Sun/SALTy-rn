Require Import GroupGeometry GroupContext.
From C03ZeroNormalize Require Import ZeroNormalize.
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
From C03PublicCaller256 Require Import unit_goal.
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
 repeat first[assumption|reflexivity|apply conj];first[solve[lia]|solve[ring]|solve[byte_delta_ring]].
Ltac cancel_checked := forget_arrays_checked;opaque_leaves;sepcon_assoc_change;fast_cancel.
Ltac structural_checked := lazymatch goal with |- _ |-- ?Q => first[
 only_pure Q;pure_checked
 |repeat progress rewrite <-logic_equiv_andp_assoc;
 apply _derivable1_andp_intros;[pure_checked|cancel_checked]
 |cancel_checked] end.
From C03ZeroNormalize Require Import ZeroNormalize.
Require Import GroupContext.
From C03RegisterAddress Require Import RegisterAddress.
Ltac normalize_scalar_stores_math := repeat first[
 multimatch goal with |- ?P |-- ?Q =>
  multimatch Q with context[store_ptr ?p ?wanted] =>
   multimatch P with context[store_ptr p ?actual] =>
    tryif constr_eq actual wanted then fail 1 else
    let HE:=fresh in assert(HE:actual=wanted) by first[solve[lia]|solve[ring]|solve[byte_delta_ring]];rewrite HE end end end
 |multimatch goal with |- ?P |-- ?Q =>
  multimatch Q with context[store_uint64 ?p ?wanted] =>
   multimatch P with context[store_uint64 p ?actual] =>
    tryif constr_eq actual wanted then fail 1 else
    let HE:=fresh in assert(HE:actual=wanted) by first[solve[lia]|solve[ring]|solve[byte_delta_ring]];rewrite HE end end end].
From C03ReadGeometryC Require Import ReadGeometryC.
From C03FunctionalJoins Require Import ZeroPlus.
From C03FourCanonicalTwo Require Import FourCanonical.
From C03TailOffsets Require Import TailOffsets.
Require Import PointerSlot.
From C03Gemm Require Import ProbeGeometry RowsHeap.
Require Import CanonicalVsl.
Lemma proof_of_verify_public_neon_partial_solve_wit_9 : verify_public_neon_partial_solve_wit_9.
Proof. unfold verify_public_neon_partial_solve_wit_9,verify_public_neon_partial_solve_wit_9_aux;intro Hpartial;clear Hpartial;intros;pose proof canonical_vsl8;pose proof canonical_vsl16;subst cn_stride_pre; assert(HG : probe_geometry mr_pre nc_pre kc_pre a_stride_pre cm_stride_pre a_pre w_pre c_pre params_pre) by (unfold probe_geometry;repeat split;first[assumption|reflexivity|qcp_integer_normalize;lia]); assert(HR : forall r,0<=r<4 ->0<=row_alias mr_pre r<mr_pre) by (intros;apply row_alias_range;lia);pose proof(HR 0 ltac:(lia));pose proof(HR 1 ltac:(lia));pose proof(HR 2 ltac:(lia));pose proof(HR 3 ltac:(lia));structural_checked. Qed.
Set Printing All.
Print Assumptions proof_of_verify_public_neon_partial_solve_wit_9.
