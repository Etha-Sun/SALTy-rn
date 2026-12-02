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
From RmaxRvv128 Require Import shim_vle8m8_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Module Checked_shim_vle8m8 : shim_vle8m8_goal.VC_Correct.
Include CheckedRmaxChar.
Include CheckedMod1.
Lemma proof_of_qcp_p_vle8_v_i8m8_safety_wit_1 : qcp_p_vle8_v_i8m8_safety_wit_1.
Proof. unfold qcp_p_vle8_v_i8m8_safety_wit_1; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vle8_v_i8m8_safety_wit_2 : qcp_p_vle8_v_i8m8_safety_wit_2.
Proof. unfold qcp_p_vle8_v_i8m8_safety_wit_2; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vle8_v_i8m8_safety_wit_3 : qcp_p_vle8_v_i8m8_safety_wit_3.
Proof. unfold qcp_p_vle8_v_i8m8_safety_wit_3; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vle8_v_i8m8_entail_wit_1 : qcp_p_vle8_v_i8m8_entail_wit_1.
Proof.
  unfold qcp_p_vle8_v_i8m8_entail_wit_1; right; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try apply rv_sublist_0_0.
Qed.
Lemma proof_of_qcp_p_vle8_v_i8m8_entail_wit_2 : qcp_p_vle8_v_i8m8_entail_wit_2.
Proof.
  unfold qcp_p_vle8_v_i8m8_entail_wit_2; left; intros.
  match goal with |- context[CharArray.full qcp_a0_pre ?m ?l] =>
    prop_apply (CharArray.full_Zlength qcp_a0_pre m l);
    Intros;
    rewrite (rv_sublist_snoc l i m) by (try assumption; lia)
  end.
  entailer!.
  all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vle8_v_i8m8_entail_wit_3 : qcp_p_vle8_v_i8m8_entail_wit_3.
Proof.
  unfold qcp_p_vle8_v_i8m8_entail_wit_3; right; intros.
  assert (Hi : i = qcp_a1_pre) by lia. subst i.
  entailer!.
  all: try apply Z.rem_1_r.
  all: try (rewrite Z.sub_diag, rv_repeat_Z_0, app_nil_r; reflexivity).
Qed.
Lemma proof_of_qcp_p_vle8_v_i8m8_entail_wit_4 : qcp_p_vle8_v_i8m8_entail_wit_4.
Proof.
  unfold qcp_p_vle8_v_i8m8_entail_wit_4; right; intros; entailer!.
  all: try (replace (i_2 + 1 - qcp_a1_pre) with ((i_2 - qcp_a1_pre) + 1) by lia;
            rewrite repeat_Z_tail by lia; rewrite app_assoc; reflexivity).
Qed.
Lemma proof_of_qcp_p_vle8_v_i8m8_return_wit_1 : qcp_p_vle8_v_i8m8_return_wit_1.
Proof.
  unfold qcp_p_vle8_v_i8m8_return_wit_1; right; intros.
  assert (Hi : i_2 = 128) by lia. subst i_2.
  Exists (repeat_Z 0 (128 - qcp_a1_pre)).
  entailer!.
  all: try (rewrite rv_Zlength_repeat_Z by lia; reflexivity).
Qed.
Lemma proof_of_qcp_p_vle8_v_i8m8_partial_solve_wit_1 : qcp_p_vle8_v_i8m8_partial_solve_wit_1.
Proof.
  unfold qcp_p_vle8_v_i8m8_partial_solve_wit_1; intros.
  match goal with |- context[CharArray.full qcp_a0_pre ?m ?l] =>
    sep_apply_l_atomic (CharArray.full_split_to_missing_i qcp_a0_pre i m l 0)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vle8_v_i8m8_partial_solve_wit_2 : qcp_p_vle8_v_i8m8_partial_solve_wit_2.
Proof.
  unfold qcp_p_vle8_v_i8m8_partial_solve_wit_2; intros.
  match goal with |- context[CharArray.undef_seg ?p i 128] =>
    sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_missing_i p i i 128)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vle8_v_i8m8_partial_solve_wit_3 : qcp_p_vle8_v_i8m8_partial_solve_wit_3.
Proof.
  unfold qcp_p_vle8_v_i8m8_partial_solve_wit_3; intros.
  match goal with |- context[CharArray.undef_seg ?p i_2 128] =>
    sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_missing_i p i_2 i_2 128)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
End Checked_shim_vle8m8.
