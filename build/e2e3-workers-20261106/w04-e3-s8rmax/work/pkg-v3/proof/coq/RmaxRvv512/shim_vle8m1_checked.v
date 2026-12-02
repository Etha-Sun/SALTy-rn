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
From RmaxRvv512 Require Import shim_vle8m1_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Module Checked_shim_vle8m1 : shim_vle8m1_goal.VC_Correct.
Include CheckedRmaxChar.
Include CheckedMod1.
Lemma proof_of_qcp_p_vle8_v_i8m1_safety_wit_1 : qcp_p_vle8_v_i8m1_safety_wit_1.
Proof. unfold qcp_p_vle8_v_i8m1_safety_wit_1; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vle8_v_i8m1_safety_wit_2 : qcp_p_vle8_v_i8m1_safety_wit_2.
Proof. unfold qcp_p_vle8_v_i8m1_safety_wit_2; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vle8_v_i8m1_entail_wit_1 : qcp_p_vle8_v_i8m1_entail_wit_1.
Proof.
  unfold qcp_p_vle8_v_i8m1_entail_wit_1; right; intros; entailer!.
  all: try apply rv_repeat_Z_0.
Qed.
Lemma proof_of_qcp_p_vle8_v_i8m1_entail_wit_2 : qcp_p_vle8_v_i8m1_entail_wit_2.
Proof.
  unfold qcp_p_vle8_v_i8m1_entail_wit_2; right; intros; entailer!.
  all: try (rewrite repeat_Z_tail by lia; reflexivity).
Qed.
Lemma proof_of_qcp_p_vle8_v_i8m1_return_wit_1 : qcp_p_vle8_v_i8m1_return_wit_1.
Proof.
  unfold qcp_p_vle8_v_i8m1_return_wit_1; right; intros.
  assert (Hi : i = 64) by lia. subst i.
  Exists (repeat_Z x (64 - 1)).
  entailer!.
  all: try (rewrite rv_Zlength_repeat_Z by lia; reflexivity).
  all: try (rewrite (rv_repeat_Z_cons x 64) by lia; cancel).
Qed.
Lemma proof_of_qcp_p_vle8_v_i8m1_partial_solve_wit_1 : qcp_p_vle8_v_i8m1_partial_solve_wit_1.
Proof.
  unfold qcp_p_vle8_v_i8m1_partial_solve_wit_1; intros.
  match goal with |- context[CharArray.undef_seg ?p i 64] =>
    sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_missing_i p i i 64)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
all: try apply Z.rem_1_r.
Qed.
End Checked_shim_vle8m1.
