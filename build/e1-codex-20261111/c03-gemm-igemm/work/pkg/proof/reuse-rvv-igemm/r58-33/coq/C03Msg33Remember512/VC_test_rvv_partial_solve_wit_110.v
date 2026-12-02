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
Ltac rvv_head t := lazymatch t with ?f ?x=>rvv_head f|_=>constr:(t)end.
Ltac rvv_list_head h := first[constr_eq h rv_vfmacc_vf_list|constr_eq h rv_vle_f32_list|constr_eq h rv_vfmin_vv_list|constr_eq h rv_vfmax_vv_list].
Ltac abstract_rvv_values :=
 repeat multimatch goal with |-context[app ?x ?t]=>let h:=rvv_head x in rvv_list_head h;
  let V:=fresh "RememberedVector"in let E:=fresh "VectorEquation"in remember(app x t)as V eqn:E in *;clear E end;
 repeat multimatch goal with |-context[rv_vfmv_v_f_list ?n ?f]=>
  let V:=fresh "RememberedBound"in let E:=fresh "BoundEquation"in remember(rv_vfmv_v_f_list n f)as V eqn:E in *;clear E end.
Lemma proof_of_test_rvv_partial_solve_wit_110 : C03Msg33Rvv512.unit_goal.test_rvv_partial_solve_wit_110.
Proof. unfold C03Msg33Rvv512.unit_goal.test_rvv_partial_solve_wit_110;lazymatch goal with |-or _ _=>left|_=>idtac end;intros;try discriminate;
repeat multimatch goal with H : ?x = ?e |- _ => is_var x;let t:=type of x in constr_eq t Z;subst x end;
repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *;try(change Arch64.ptr_size_Z with 8 in *);
qcp_zero_normalize;normalize_register_fields;try unfold UndefStructPredvfloat32m4_t;normalize_register_fields.
abstract_rvv_values.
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
