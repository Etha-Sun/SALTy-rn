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
Require Import Qs8Rsum.Model Qs8Rsum.RvvState RsumRvv128.Types.
Local Open Scope sac.
From RsumStrategies Require Import rsum_strategy_goal.
From RsumStrategies Require Import rsum_strategy_proof.


Local Opaque CharArray.full UCharArray.full UIntArray.full UShortArray.full rs_rwide rs_rnarrow rs_prefix rv_vwadd16_tu_list rv_vwadd_wv_i32_list rv_vle_s8_list rv_vget_list rv_vadd_vv_u32_list rv_vmv_v_x_u32_list rv_vmv_v_x_u16_list rv_vredsum_val rv_vmv_x_s_s32.
From Qs8Rsum Require Import FastSep.
From RsumRvv128 Require Import flat_goal.
Lemma proof_of_test_rvv_partial_solve_wit_28 : test_rvv_partial_solve_wit_28.
Proof.
  unfold test_rvv_partial_solve_wit_28, test_rvv_partial_solve_wit_28_aux.
  intros; poly_store_unfold; Rename pre_process_pure; unfold UndefStructPredvint8m2_t, UndefStructPredvint16m4_t, UndefStructPredvint32m1_t, UndefStructPredvint32m2_t, UndefStructPredvint32m4_t, UndefStructPredvint32m8_t, rs_c004 in *;
  repeat match goal with H: _ /\ _ |- _ => destruct H end;
  repeat match goal with
  | H: ?x = Z.pos ?c |- _ => is_var x; subst x
  | H: ?x = Z.neg ?c |- _ => is_var x; subst x
  | H: ?x = Z0 |- _ => is_var x; subst x
  end;
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
  rewrite ?local_field_address;
  repeat rewrite Z.quot_1_r in *;
  repeat match goal with |- ?lhs |-- ?rhs =>
    match rhs with
    | context[UShortArray.undef_full ?p ?n] => match lhs with context[UShortArray.full p n ?v] => fsep_apply(UShortArray.full_to_undef_full p n v) end
    | context[UIntArray.undef_full ?p ?n] => match lhs with context[UIntArray.full p n ?v] => fsep_apply(UIntArray.full_to_undef_full p n v) end
    | context[UCharArray.undef_full ?p ?n] => match lhs with context[UCharArray.full p n ?v] => fsep_apply(UCharArray.full_to_undef_full p n v) end
    end
  end;
  repeat lazymatch goal with
  | |- _ |-- “ _ ” && _ => apply coq_prop_andp_right;[|solve[assumption|reflexivity|repeat split;lia]]
  end;
  try(apply dump_spatial_left;solve[assumption|reflexivity|repeat split;lia]);
  try solve[apply derivable1_refl]; cancel; try lia.
Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_28.
