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
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor.
Require Import C03Gemm.KernelSpec C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress IgemmModel.
Require Import RvvVector RvvOriginalVector IgemmConditions.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03Msg27Rvv256.unit_goal C03IgemmActual.Tactics C03Msg27Support.RvvArithmetic C03Msg30Support.SelectedAddress C03Msg27Support.ClampVV C03IgemmSupport.ZeroNormalize C03Msg29bLoadSupport.IgemmLoadBounds.

Require Import C03Msg27Rvv256.Layouts C03Msg27Support.AddressEq C03IgemmSupport.ZeroNormalize.
Ltac guard_append a b :=
lazymatch a with
| nil => b
| cons ?p ?ps => let tail:=guard_append ps b in constr:(cons p tail)
end.
Ltac guard_leaves Q :=
lazymatch Q with
| coq_prop ?p => constr:(cons p (@nil Prop))
| andp ?A ?B => let a:=guard_leaves A in let b:=guard_leaves B in guard_append a b
| _ => constr:(@nil Prop)
end.
Ltac guard_prefix n ps :=
lazymatch n with
| O => constr:(True)
| S ?m => lazymatch ps with
  | cons ?p ?rest => let tail := guard_prefix m rest in constr:(p /\ tail)
  end
end.
Ltac align_resource_arguments :=
repeat multimatch goal with |-context[uniform ?p]=>progress ring_simplify p end;
repeat multimatch goal with |- ?P |-- ?Q =>
 first[
 multimatch Q with context[FloatArray.undef_full ?a ?n]=>
 multimatch P with context[FloatArray.undef_full ?b ?n]=>
 let E:=fresh in assert(E:a=b)by first[ring|lia];progress rewrite E
 end end
 | multimatch Q with context[out_state ?mr ?c ?cm ?n ?k ?A ?W ?lo ?hi (uniform ?a)]=>
 multimatch P with context[out_state mr c cm n k A W lo hi (uniform ?b)]=>
 let E:=fresh in assert(E:a=b)by first[ring|lia];progress rewrite E
 end end]
end.
Lemma proof_of_test_rvv_partial_solve_wit_191:C03Msg27Rvv256.unit_goal.test_rvv_partial_solve_wit_191.
Proof. unfold C03Msg27Rvv256.unit_goal.test_rvv_partial_solve_wit_191,C03Msg27Rvv256.unit_goal.test_rvv_partial_solve_wit_191_aux.
intro HUnused;clear HUnused.
lazymatch goal with |-or _ _=>left|_=>idtac end;intros.
match goal with |- _ |-- ?Q => let leaves:=guard_leaves Q in let ps:=leaves in let P:=guard_prefix constr:(7%nat) ps in assert(HNewGuards:P)end.
{
subst;qcp_zero_normalize;repeat rewrite Z.sub_0_r in *;repeat rewrite Z.add_0_r in *.
pose proof(Z.quot_pos KC 4 ltac:(lia)ltac:(lia))as HK.
pose proof(Z.quot_pos KS 8 ltac:(lia)ltac:(lia))as HE.
match goal with H:igemm_nan_free ?n ?K ?zero ?entries ?refs ?blocks ?weights ?low ?high |- _ =>
pose proof(proj2 H)as HNan;unfold total_depth in HNan;
match goal with HL : Zlength refs = ?E |- _ =>rewrite HL in HNan end;
replace(K*(KS ÷ 8))with((KS ÷ 8)*K)in HNan by ring
end.
multimatch goal with
| H:rvv_acc_vec ?v ?n ?k ?k ?col ?A ?weights ?V |-context[rvv_result_vec ?v ?n ?k ?col ?A ?weights
(app(rv_vfmax_vv_list ?v (app(rv_vfmin_vv_list ?v ?V (rv_vfmv_v_f_list ?cap(bits32 ?high)))?TM)(rv_vfmv_v_f_list ?cap(bits32 ?low)))?TX) ?low ?high]=>
pose proof(C03Msg27Support.ClampVV.original_clamp_vv_result cap v n k col A weights V low high TM TX ltac:(lia)ltac:(nia)ltac:(lia)ltac:(lia)HNan H)as HResult
end.
repeat first[assumption|reflexivity|apply conj];lia.

}
repeat match type of HNewGuards with _ /\ _ => let HLeft:=fresh in let HRight:=fresh in destruct HNewGuards as[HLeft HRight];rename HRight into HNewGuards end.
subst;qcp_zero_normalize;repeat rewrite Z.sub_0_r in *;repeat rewrite Z.add_0_r in *.
try unfold UndefStructPredvfloat32m4_t in *;normalize_register_fields;align_resource_arguments;structural_checked.
Qed.
