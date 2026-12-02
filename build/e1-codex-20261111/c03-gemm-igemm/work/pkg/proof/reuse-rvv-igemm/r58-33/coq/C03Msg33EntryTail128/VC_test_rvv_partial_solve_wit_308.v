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


Require Import C03Msg33Rvv128.unit_goal C03IgemmActual.Tactics C03Msg27Support.RvvArithmetic C03Msg30Support.SelectedAddress.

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
Ltac rvv_head t := lazymatch t with ?f ?x=>rvv_head f|_=>constr:(t)end.
Ltac rvv_list_head h := first[constr_eq h rv_vfmacc_vf_list|constr_eq h rv_vle_f32_list|constr_eq h rv_vfmin_vv_list|constr_eq h rv_vfmax_vv_list].
Ltac abstract_rvv_values :=
 repeat multimatch goal with |-context[app ?x ?t]=>let h:=rvv_head x in rvv_list_head h;
  let V:=fresh "RememberedVector"in let E:=fresh "VectorEquation"in remember(app x t)as V eqn:E in *;clear E end;
 repeat multimatch goal with |-context[rv_vfmv_v_f_list ?n ?f]=>
  let V:=fresh "RememberedBound"in let E:=fresh "BoundEquation"in remember(rv_vfmv_v_f_list n f)as V eqn:E in *;clear E end.
Lemma proof_of_test_rvv_partial_solve_wit_308 : C03Msg33Rvv128.unit_goal.test_rvv_partial_solve_wit_308.
Proof. unfold C03Msg33Rvv128.unit_goal.test_rvv_partial_solve_wit_308,C03Msg33Rvv128.unit_goal.test_rvv_partial_solve_wit_308_aux;
intro HUnused;clear HUnused;intros.
try subst kc_pre;try subst ks_pre;try subst zero_pre;try subst a_offset_pre.
multimatch goal with HM:input_mapping ?K ?zero ?off ?entries ?refs ?blocks,
 HL:Zlength ?refs = ?count, HP:?p > 0, HB:?p <= ?count,HNE:Znth(?count - ?p)?entries 0 <> ?zero
 |-context[unsigned_last_nbits(unsigned_last_nbits(Znth(?count - ?p)?entries 0)64+?off)64]=>
 assert(HR:0<=count-p<Zlength refs)by(clear -HL HP HB;lia);
 pose proof(C03Msg30Support.SelectedAddress.selected_nonzero_cast K zero off entries refs blocks (count-p) HM HR HNE)as HEq
end.

match goal with |- _ |-- ?Q => let ps:=guard_leaves Q in let P:=guard_prefix constr:(8%nat) ps in assert(HNewGuards:P)end.
{ try rewrite HEq;repeat first[assumption|reflexivity|apply conj];lia. }
repeat match type of HNewGuards with _ /\ _ => let L:=fresh in let R:=fresh in destruct HNewGuards as[L R];rename R into HNewGuards end.
try unfold UndefStructPredvfloat32m4_t;normalize_register_fields.
repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros.
- pure_checked.
- rewrite HEq;cancel_checked.
Qed.
