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
Lemma proof_of_test_neon_partial_solve_wit_332:C03ActualNeon.unit_goal.test_neon_partial_solve_wit_332.
Proof.  unfold C03ActualNeon.unit_goal.test_neon_partial_solve_wit_332,C03ActualNeon.unit_goal.test_neon_partial_solve_wit_332_aux;intro Hpartial;clear Hpartial;intros;intros;subst;repeat rewrite sizeof_float in *;unfold UndefStructPredfloat32x4_t,UndefStructPredfloat32x2_t in *;repeat rewrite FloatArray.undef_full_empty in *;repeat rewrite UIntArray.undef_full_empty in *;normalize_register_fields;try pose proof(group_count_positive_C N0 KC0 ltac:(scalar_premise) ltac:(scalar_premise)) as HCPositive;try pose proof(bias_group_C N0 nc KC0 ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise)) as HCBiasnc;try pose proof(weight_groups_main_C N0 nc KC0 k ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise)) as [HCMainnck [HCMainNextnck HDeltanck]];try pose proof(weight_groups_tail_C N0 nc KC0 k ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise)) as [HCTailnck HTDeltanck];try pose proof(weight_groups_main_C N0 nc KC0 KC0 ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise)) as [HCMainncKC0 [HCMainNextncKC0 HDeltancKC0]];try pose proof(weight_groups_tail_C N0 nc KC0 KC0 ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise)) as [HCTailncKC0 HTDeltancKC0];try pose proof(bias_group_C N0 N0 KC0 ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise)) as HCBiasN0;try pose proof(weight_groups_main_C N0 N0 KC0 k ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise)) as [HCMainN0k [HCMainNextN0k HDeltaN0k]];try pose proof(weight_groups_tail_C N0 N0 KC0 k ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise)) as [HCTailN0k HTDeltaN0k];try pose proof(weight_groups_main_C N0 N0 KC0 KC0 ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise)) as [HCMainN0KC0 [HCMainNextN0KC0 HDeltaN0KC0]];try pose proof(weight_groups_tail_C N0 N0 KC0 KC0 ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise)) as [HCTailN0KC0 HTDeltaN0KC0];try pose proof(defined_prefix_bounds N0 (Z.quot KC0 4) W M0 0 ltac:(lia) ltac:(apply Z.quot_pos;lia) ltac:(unfold PackedHeap.group_count,GemmModel.panel_count;rewrite<-(Z.quot_div_nonneg(N0+7)8) by lia;split;lia) ltac:(assumption)) as HMFirst;try pose proof(read_delta_geometry_C AB0 KC0 k 1 ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(first[scalar_premise|apply positive_four_C;assumption])) as [HRL01 [HRU01 HRE01]];try pose proof(read_delta_geometry_C AB0 KC0 k 2 ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(first[scalar_premise|apply positive_four_C;assumption])) as [HRL02 [HRU02 HRE02]];try pose proof(read_delta_geometry_C AB1 KC0 k 1 ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(first[scalar_premise|apply positive_four_C;assumption])) as [HRL11 [HRU11 HRE11]];try pose proof(read_delta_geometry_C AB1 KC0 k 2 ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(first[scalar_premise|apply positive_four_C;assumption])) as [HRL12 [HRU12 HRE12]];try pose proof(read_delta_geometry_C AB2 KC0 k 1 ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(first[scalar_premise|apply positive_four_C;assumption])) as [HRL21 [HRU21 HRE21]];try pose proof(read_delta_geometry_C AB2 KC0 k 2 ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(first[scalar_premise|apply positive_four_C;assumption])) as [HRL22 [HRU22 HRE22]];try pose proof(read_delta_geometry_C AB3 KC0 k 1 ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(first[scalar_premise|apply positive_four_C;assumption])) as [HRL31 [HRU31 HRE31]];try pose proof(read_delta_geometry_C AB3 KC0 k 2 ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(scalar_premise) ltac:(first[scalar_premise|apply positive_four_C;assumption])) as [HRL32 [HRU32 HRE32]];qcp_zero_plus;normalize_scalar_stores_math;canonical_mul_four;assert(EW:BW0+32*(Z.quot KC0 4+1)*Z.quot(N0-nc)8=BW0+32*(Z.quot(N0-nc)8*(Z.quot KC0 4+1))) by ring;rewrite EW in *;qcp_zero_normalize;mixed_views;structural_checked.  Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_partial_solve_wit_332.
