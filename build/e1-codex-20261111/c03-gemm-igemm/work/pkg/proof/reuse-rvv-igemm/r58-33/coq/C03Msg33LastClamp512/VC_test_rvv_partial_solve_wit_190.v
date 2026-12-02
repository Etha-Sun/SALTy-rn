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


Require Import C03Msg33Rvv512.unit_goal C03IgemmActual.Tactics C03Msg33Rvv512.Layouts C03Msg27Support.RvvArithmetic C03Msg30Support.SelectedAddress C03Msg27Support.EntryFacts C03Msg27Support.ClampVV C03IgemmSupport.ZeroNormalize.

Require Import C03Msg33Rvv512.Layouts C03Msg27Support.AddressEq C03IgemmSupport.ZeroNormalize.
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
Ltac leave_out_state l := lazymatch l with
| nil => idtac
| cons(norm_asrt ?v)?tail =>
 first[lazymatch v with out_state _ _ _ _ _ _ _ _ _ _ => idtac end|
 let cell:=fresh "cell"in let E:=fresh in remember v as cell eqn:E;clear E];leave_out_state tail
end.
Ltac opaque_except_output := match goal with |-?P |-- _=>let leaves:=All_listasrts P in leave_out_state leaves end.
Lemma proof_of_test_rvv_partial_solve_wit_190 : C03Msg33Rvv512.unit_goal.test_rvv_partial_solve_wit_190.
Proof. unfold C03Msg33Rvv512.unit_goal.test_rvv_partial_solve_wit_190,C03Msg33Rvv512.unit_goal.test_rvv_partial_solve_wit_190_aux;
intro HUnused;clear HUnused;intros.
match goal with |- _ |-- ?Q => let ps:=guard_leaves Q in let P:=guard_prefix constr:(7%nat) ps in assert(HNewGuards:P)end.
{
repeat multimatch goal with H : ?x = ?e |- _ => is_var x;let t:=type of x in constr_eq t Z;subst x end;qcp_zero_normalize;repeat rewrite Z.sub_0_r in *;repeat rewrite Z.add_0_r in *.
pose proof(Z.quot_pos KC 4 ltac:(lia)ltac:(lia))as HK.
pose proof(Z.quot_pos KS 8 ltac:(lia)ltac:(lia))as HE.
match goal with H:igemm_nan_free ?n ?K ?zero ?entries ?refs ?blocks ?weights ?low ?high |- _ =>
pose proof(proj2 H)as HNan;unfold total_depth in HNan;
match goal with HL : Zlength refs = ?E |- _ =>rewrite HL in HNan end;
replace(K*(KS ÷ 8))with((KS ÷ 8)*K)in HNan by ring
end.
assert (HKPos:0<KC ÷ 4)by(pose proof(Z.quot_le_lower_bound KC 4 1 ltac:(lia)ltac:(lia));lia).
assert (HPFinal:p=1)by lia;subst p.
repeat multimatch goal with
 HAcc : rvv_acc_vec ?v N ((KS ÷ 8)*(KC ÷ 4)) (((KS ÷ 8)-1)*(KC ÷ 4)) ?col (flat_inputs Blocks Refs (KC ÷ 4)) W ?V |- _ =>
 let HOld:=fresh "HOld" in rename HAcc into HOld;
 assert (HSeed:rvv_acc_vec v N (total_depth (KC ÷ 4) Refs) (((KS ÷ 8)-1)*(KC ÷ 4)) col (flat_inputs Blocks Refs (KC ÷ 4)) W V)by(unfold total_depth;match goal with HL:Zlength Refs=KS ÷ 8 |- _=>rewrite HL end;replace((KC ÷ 4)*(KS ÷ 8))with((KS ÷ 8)*(KC ÷ 4))by ring;exact HOld);
 let HAdvance:=fresh "HAdvance" in
 match goal with HM : input_mapping (KC ÷ 4) ?zero ?off ?entries Refs Blocks |- _ =>
 pose proof(C03Msg27Support.EntryFacts.rvv_zero_entry_vec N (KC ÷ 4) zero off entries Refs Blocks W lo hi ((KS ÷ 8)-1) col v V HKPos HM ltac:(lia)ltac:(lia)ltac:(first[assumption|reflexivity])ltac:(assumption)HSeed)as HAdvance
 end;
 clear HSeed HOld;
 unfold total_depth in HAdvance;
 match goal with HL:Zlength Refs=KS ÷ 8 |- _=>rewrite HL in HAdvance end;
 replace((KC ÷ 4)*(KS ÷ 8))with((KS ÷ 8)*(KC ÷ 4))in HAdvance by ring;
 replace((((KS ÷ 8)-1)+1)*(KC ÷ 4))with((KS ÷ 8)*(KC ÷ 4))in HAdvance by ring
end.
multimatch goal with
| H:rvv_acc_vec ?v ?n ?k ?k ?col ?A ?weights ?V |-context[rvv_result_vec ?v ?n ?k ?col ?A ?weights
(app(rv_vfmax_vv_list ?v (app(rv_vfmin_vv_list ?v ?V (rv_vfmv_v_f_list ?cap(bits32 ?high)))?TM)(rv_vfmv_v_f_list ?cap(bits32 ?low)))?TX) ?low ?high]=>
pose proof(C03Msg27Support.ClampVV.original_clamp_vv_result cap v n k col A weights V low high TM TX ltac:(lia)ltac:(apply Z.mul_nonneg_nonneg;assumption)ltac:(lia)ltac:(lia)HNan H)as HResult
end.
repeat first[assumption|reflexivity|apply conj];lia.
 }
repeat match type of HNewGuards with _ /\ _ => let L:=fresh in let R:=fresh in destruct HNewGuards as[L R];rename R into HNewGuards end.
try unfold UndefStructPredvfloat32m4_t;normalize_register_fields.
repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros.
- pure_checked.
- opaque_except_output;replace(N-nc+16+vl)with(N-nc+24)by lia;cancel_checked.
Qed.
