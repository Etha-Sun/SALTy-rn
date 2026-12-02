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


Require Import C03Msg33Rvv128.unit_goal C03IgemmActual.Tactics C03Msg27Support.RvvArithmetic C03Msg30Support.WeightBounds C03Msg30Support.DepthBounds.

Require Import C03Msg33Rvv128.Layouts C03Msg27Support.AddressEq C03IgemmSupport.ZeroNormalize.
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
Lemma proof_of_test_rvv_partial_solve_wit_253 : C03Msg33Rvv128.unit_goal.test_rvv_partial_solve_wit_253.
Proof. unfold C03Msg33Rvv128.unit_goal.test_rvv_partial_solve_wit_253,C03Msg33Rvv128.unit_goal.test_rvv_partial_solve_wit_253_aux;
intro HUnused;clear HUnused;intros.
match goal with |- _ |-- ?Q => let ps:=guard_leaves Q in let P:=guard_prefix constr:(8%nat) ps in assert(HNewGuards:P)end.
{
try subst kc_pre;try subst ks_pre;try subst nc_pre;try subst w_pre;try subst a_pre;try subst params_pre;try subst c_pre.
 pose proof(Z.quot_pos KC 4 ltac:(lia)ltac:(lia))as HK.
 pose proof(Z.quot_pos KS 8 ltac:(lia)ltac:(lia))as HE.
 pose proof(Z.quot_rem KC 4 ltac:(lia))as HKBytes.
 try match goal with HB:?aa < ?ee, HH : ?ee = ?b+KC |- _ => pose proof(Z.quot_rem(aa-b)4 ltac:(lia))as HQBytes end.
 pose proof(C03Msg30Support.DepthBounds.entry_depth_range (KS ÷ 8)(KC ÷ 4)p_3(((a0_2 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p_3 ))) ) ÷ 4 ))0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia))as HDepth.
 pose proof(C03Msg30Support.WeightBounds.group_offset_bounds N nc_5 0 ((KS ÷ 8)*(KC ÷ 4)) (1+((KS ÷ 8)-p_3)*(KC ÷ 4)+((a0_2 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p_3 ))) ) ÷ 4 )+0) ltac:(lia)ltac:(lia)ltac:(lia)ltac:(rewrite <-Z.rem_mod_nonneg by lia;lia)ltac:(apply Z.mul_nonneg_nonneg;lia)ltac:(lia))as HGroup.
 pose proof(Z.le_min_l nc_5 8)as HMinL;pose proof(Z.le_min_r nc_5 8)as HMinR;assert(HMinP:0<=Z.min nc_5 8)by(apply Z.min_glb;lia).
match goal with HWF:packed_wf N ((KS ÷ 8)*(KC ÷ 4)) ?Weights ?Masks |- _ => pose proof(C03Msg30Support.WeightBounds.group_offset_prefix N nc_5 0 ((KS ÷ 8)*(KC ÷ 4)) (1+((KS ÷ 8)-p_3)*(KC ÷ 4)+((a0_2 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p_3 ))) ) ÷ 4 )+0) Weights Masks vl ltac:(lia)ltac:(lia)ltac:(lia)ltac:(rewrite <-Z.rem_mod_nonneg by lia;lia)ltac:(apply Z.mul_nonneg_nonneg;lia)ltac:(lia)HWF ltac:(lia)ltac:(lia))as HPrefix;
 replace((((N-nc_5)÷8+0)*((KS ÷ 8)*(KC ÷ 4)+1))+(1+((KS ÷ 8)-p_3)*(KC ÷ 4)+((a0_2 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p_3 ))) ) ÷ 4 )+0))with(((((N-nc_5)÷8+0)*((KS ÷ 8)*(KC ÷ 4)+1))+1+((KS ÷ 8)-p_3)*(KC ÷ 4)+((a0_2 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p_3 ))) ) ÷ 4 )+0))in HPrefix by ring end.
 match goal with E : w0 = ?e |- _ => rewrite E end.
 repeat rewrite sizeof_float.
 repeat multimatch goal with |-context[Z.quot ?e 32]=>
 let Eq:=fresh in assert(Eq:e=(((((N-nc_5)÷8+0)*((KS ÷ 8)*(KC ÷ 4)+1))+1+((KS ÷ 8)-p_3)*(KC ÷ 4)+((a0_2 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p_3 ))) ) ÷ 4 )+0))*32)by ring;
 rewrite Eq; rewrite Z.quot_mul by lia end.
 repeat multimatch goal with
 | |-context[Z.quot ?e 4]=>let E:=fresh in assert(E:e=0)by ring;rewrite E;rewrite Z.quot_0_l by lia
 | |-context[Z.rem ?e 4]=>let E:=fresh in assert(E:e=0)by ring;rewrite E;rewrite Z.rem_0_l by lia
 end.
 repeat split;lia.
}
repeat match type of HNewGuards with _ /\ _ => let L:=fresh in let R:=fresh in destruct HNewGuards as[L R];rename R into HNewGuards end;
repeat multimatch goal with H : ?x = ?e |- _ => is_var x;let t:=type of x in constr_eq t Z;subst x end;
repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *;try(change Arch64.ptr_size_Z with 8 in *);
qcp_zero_normalize;normalize_register_fields;try unfold UndefStructPredvfloat32m4_t;normalize_register_fields.
lazymatch goal with |- _ |-- ?Q =>
tryif(only_pure Q)then pure_checked else
lazymatch Q with
| andp _ _ => repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[pure_checked|repeat multimatch goal with H : ?P |- _ => lazymatch type of P with Prop => lazymatch P with @eq _ _ _ => fail | _=>clear H end end end;
repeat multimatch goal with H : ?x = ?e |- _ => is_var x;lazymatch goal with |-context[x]=>subst x end end;
cancel_checked]
| _ => repeat multimatch goal with H : ?P |- _ => lazymatch type of P with Prop => lazymatch P with @eq _ _ _ => fail | _=>clear H end end end;
repeat multimatch goal with H : ?x = ?e |- _ => is_var x;lazymatch goal with |-context[x]=>subst x end end;
cancel_checked
end end. Qed.
