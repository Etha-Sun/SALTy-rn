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


Require Import C03Msg33Rvv512.unit_goal C03Msg33Rvv512.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg27Support.AddressEq.

Require Import C03Msg27Support.EntryFacts C03Msg27Support.RvvPacked C03Msg29bSupport.IgemmBounds.
Ltac rvv_head t := lazymatch t with ?f ?x=>rvv_head f|_=>constr:(t)end.
Ltac rvv_list_head h := first[constr_eq h rv_vfmacc_vf_list|constr_eq h rv_vle_f32_list|constr_eq h rv_vfmin_vv_list|constr_eq h rv_vfmax_vv_list].
Ltac abstract_rvv_values :=
 repeat multimatch goal with |-context[app ?x ?t]=>let h:=rvv_head x in rvv_list_head h;
  let V:=fresh "RememberedVector"in let E:=fresh "VectorEquation"in remember(app x t)as V eqn:E in *;clear E end;
 repeat multimatch goal with |-context[rv_vfmv_v_f_list ?n ?f]=>
  let V:=fresh "RememberedBound"in let E:=fresh "BoundEquation"in remember(rv_vfmv_v_f_list n f)as V eqn:E in *;clear E end.
Lemma proof_of_test_rvv_entail_wit_7_1:C03Msg33Rvv512.unit_goal.test_rvv_entail_wit_7_1.
Proof. unfold C03Msg33Rvv512.unit_goal.test_rvv_entail_wit_7_1;lazymatch goal with |-or _ _=>left|_=>idtac end;intros.

assert(HKDiv:KC=(KC ÷ 4)*4)by(pose proof(Z.quot_rem KC 4 ltac:(lia));lia).
repeat multimatch goal with
 HAcc:rvv_acc_vec ?vl N ((KS ÷ 8)*(KC ÷ 4)) (((KS ÷ 8)-?pg)*(KC ÷ 4)+((?a-input_address Blocks Refs ((KS ÷ 8)-?pg))÷4)) ?col (flat_inputs Blocks Refs (KC ÷ 4)) W ?V |- _=>
 let EQ:=fresh "ExitIndex"in
 assert(EQ:(a-input_address Blocks Refs ((KS ÷ 8)-pg))÷4=KC÷4)by(
 pose proof(Z.quot_le_lower_bound (a-input_address Blocks Refs ((KS ÷ 8)-pg))4 (KC÷4)ltac:(lia)ltac:(lia));lia);
 rewrite EQ in *;
 replace(((KS ÷ 8)-pg)*(KC ÷ 4)+KC÷4)with(((KS ÷ 8)-(pg-1))*(KC ÷ 4))in * by ring
end.
repeat multimatch goal with H : ?x = ?e |- _=>is_var x;let t:=type of x in constr_eq t Z;subst x end.
repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *.
try(change Arch64.ptr_size_Z with 8 in *);
repeat multimatch goal with H:selected_address ?a ?z ?o=input_address ?bs ?rs ?e |- _=>rewrite H in * end;
qcp_zero_normalize;normalize_register_fields.
repeat multimatch goal with |-context[Z.quot ?e 4]=>let E:=fresh in assert(E:e=0)by ring;rewrite E;repeat rewrite Z.quot_0_l by lia end.
match goal with |-?P |-- _=>
let V3:=multimatch P with context[UIntArray.full ?p ?n ?V]=>lazymatch p with context["vacc3"]=>constr:(V)end end in
let V2:=multimatch P with context[UIntArray.full ?p ?n ?V]=>lazymatch p with context["vacc2"]=>constr:(V)end end in
let V1:=multimatch P with context[UIntArray.full ?p ?n ?V]=>lazymatch p with context["vacc1"]=>constr:(V)end end in
let V0:=multimatch P with context[UIntArray.full ?p ?n ?V]=>lazymatch p with context["vacc0"]=>constr:(V)end end in
Exists V3 V2 V1 V0
end.

abstract_rvv_values.
repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros.
- unfold derivable1,andp,coq_prop;intros;repeat first[assumption|reflexivity|apply conj];first[solve[ring]|lia].
- try unfold UndefStructPredvfloat32m4_t;normalize_register_fields;cancel_checked.
Qed.
