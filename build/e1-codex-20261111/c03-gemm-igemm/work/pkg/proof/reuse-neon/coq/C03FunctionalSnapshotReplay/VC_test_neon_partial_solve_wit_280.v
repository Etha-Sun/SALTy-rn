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
Lemma proof_of_test_neon_partial_solve_wit_280:test_neon_partial_solve_wit_280.
Proof. unfold test_neon_partial_solve_wit_280,test_neon_partial_solve_wit_280_aux;intro Hpartial;clear Hpartial;intros;repeat rewrite sizeof_float in *;pose proof(low_result_vec N0 (Z.quot KC0 4) (N0-nc+4*Z.quot nc 4) (row_data MR0 0 A) W V0 lo hi ltac:(assumption)) as HLow;pose proof(offset2_nonzero nc ltac:(lia) ltac:(assumption)) as HOffset;pose proof(Z.quot_rem nc 2 ltac:(lia)) as HDivTail;assert(HRemTail:0<=Z.rem nc 2) by (rewrite Z.rem_mod_nonneg by lia;pose proof(Z.mod_pos_bound nc 2 ltac:(lia));lia);pose proof(Z.quot_pos nc 4 ltac:(lia) ltac:(lia)) as HQ4Tail;pose proof(Z.quot_pos nc 2 ltac:(lia) ltac:(lia)) as HQ2Tail;unfold UndefStructPredfloat32x4_t,UndefStructPredfloat32x2_t in *;qcp_zero_plus;normalize_register_fields;normalize_scalar_stores_math;canonical_mul_four;structural_checked. Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_partial_solve_wit_280.
