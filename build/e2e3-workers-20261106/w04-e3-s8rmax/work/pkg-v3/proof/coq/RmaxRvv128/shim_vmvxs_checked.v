Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From RmaxSpec Require Import RmaxSpec.
From RmaxRvv Require Import Lanes rmax_char_strategy_goal rmax_char_strategy_proof mod1_strategy_goal mod1_strategy_proof.
From RmaxRvv128 Require Import shim_vmvxs_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Module Checked_shim_vmvxs : shim_vmvxs_goal.VC_Correct.
Include CheckedRmaxChar.
Include CheckedMod1.
Lemma proof_of_qcp_p_vmv_x_s_i8m1_i8_safety_wit_1 : qcp_p_vmv_x_s_i8m1_i8_safety_wit_1.
Proof. unfold qcp_p_vmv_x_s_i8m1_i8_safety_wit_1; intros; entailer!; unfold INT_MAX, INT_MIN; simpl; lia. Qed.
Lemma proof_of_qcp_p_vmv_x_s_i8m1_i8_return_wit_1 : qcp_p_vmv_x_s_i8m1_i8_return_wit_1.
Proof. unfold qcp_p_vmv_x_s_i8m1_i8_return_wit_1; intros; entailer!. Qed.
Lemma proof_of_qcp_p_vmv_x_s_i8m1_i8_partial_solve_wit_1 : qcp_p_vmv_x_s_i8m1_i8_partial_solve_wit_1.
Proof.
  unfold qcp_p_vmv_x_s_i8m1_i8_partial_solve_wit_1; intros.
  match goal with |- CharArray.full ?p ?n _ |-- _ =>
    prop_apply (CharArray.full_Zlength p n B);
    Intros;
    sep_apply_l_atomic (CharArray.full_split_to_missing_i p 0 n B 0)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
Qed.
End Checked_shim_vmvxs.
