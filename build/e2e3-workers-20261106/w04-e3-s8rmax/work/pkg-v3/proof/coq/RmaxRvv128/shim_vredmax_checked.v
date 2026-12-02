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
From RmaxRvv128 Require Import shim_vredmax_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Module Checked_shim_vredmax : shim_vredmax_goal.VC_Correct.
Include CheckedRmaxChar.
Include CheckedMod1.
Lemma proof_of_qcp_p_vredmax_safety_wit_1 : qcp_p_vredmax_safety_wit_1.
Proof. unfold qcp_p_vredmax_safety_wit_1; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vredmax_safety_wit_2 : qcp_p_vredmax_safety_wit_2.
Proof. unfold qcp_p_vredmax_safety_wit_2; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vredmax_safety_wit_3 : qcp_p_vredmax_safety_wit_3.
Proof. unfold qcp_p_vredmax_safety_wit_3; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vredmax_safety_wit_4 : qcp_p_vredmax_safety_wit_4.
Proof. unfold qcp_p_vredmax_safety_wit_4; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vredmax_entail_wit_1 : qcp_p_vredmax_entail_wit_1.
Proof.
  unfold qcp_p_vredmax_entail_wit_1; right; intros.
  rewrite rv_sublist_0_0. simpl.
  entailer!.
Qed.
Lemma proof_of_qcp_p_vredmax_entail_wit_2_1 : qcp_p_vredmax_entail_wit_2_1.
Proof.
  unfold qcp_p_vredmax_entail_wit_2_1; left; intros qa2 qa1 qa0 r Bv Vv acc i; intros.
  zl_of Vv. Intros.
  rewrite (rv_fold_step Vv (Znth 0 Bv 0) i 128) by (try assumption; lia).
  subst acc.
  entailer!.
  all: try apply Z.rem_1_r.
  all: try (unfold zmax; lia).
Qed.
Lemma proof_of_qcp_p_vredmax_entail_wit_2_2 : qcp_p_vredmax_entail_wit_2_2.
Proof.
  unfold qcp_p_vredmax_entail_wit_2_2; left; intros qa2 qa1 qa0 r Bv Vv acc i; intros.
  zl_of Vv. Intros.
  rewrite (rv_fold_step Vv (Znth 0 Bv 0) i 128) by (try assumption; lia).
  subst acc.
  entailer!.
  all: try apply Z.rem_1_r.
  all: try (unfold zmax; lia).
Qed.
Lemma proof_of_qcp_p_vredmax_entail_wit_3 : qcp_p_vredmax_entail_wit_3.
Proof.
  unfold qcp_p_vredmax_entail_wit_3; right; intros qa2 Bv Vv acc i; intros.
  assert (Hi : i = qa2) by lia. subst i.
  entailer!.
  all: try assumption.
  all: try apply rv_repeat_Z_0.
Qed.
Lemma proof_of_qcp_p_vredmax_entail_wit_4 : qcp_p_vredmax_entail_wit_4.
Proof.
  unfold qcp_p_vredmax_entail_wit_4; right; intros; entailer!.
  all: try (rewrite repeat_Z_tail by lia; reflexivity).
Qed.
Lemma proof_of_qcp_p_vredmax_return_wit_1 : qcp_p_vredmax_return_wit_1.
Proof.
  unfold qcp_p_vredmax_return_wit_1; right; intros qa2 r Bv Vv acc i acc2 i2; intros.
  assert (Hi : i2 = 16) by lia. subst i2.
  subst acc2.
  rewrite (rv_repeat_Z_cons _ 16) by lia.
  Exists (repeat_Z (rmax_fold (Znth 0 Bv 0) (sublist 0 qa2 Vv)) (16 - 1)).
  entailer!.
  all: try (rewrite rv_Zlength_repeat_Z by lia; reflexivity).
Qed.
Lemma proof_of_qcp_p_vredmax_partial_solve_wit_1 : qcp_p_vredmax_partial_solve_wit_1.
Proof.
  unfold qcp_p_vredmax_partial_solve_wit_1; intros qa2 qa1 qa0 r Bv Vv; intros.
  match goal with |- context[CharArray.full ?p 16 Bv] =>
    sep_apply_l_atomic (CharArray.full_split_to_missing_i p 0 16 Bv 0)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vredmax_partial_solve_wit_2 : qcp_p_vredmax_partial_solve_wit_2.
Proof.
  unfold qcp_p_vredmax_partial_solve_wit_2; intros qa2 qa1 qa0 r Bv Vv acc i; intros.
  match goal with |- context[CharArray.full ?p 128 Vv] =>
    sep_apply_l_atomic (CharArray.full_split_to_missing_i p i 128 Vv 0)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vredmax_partial_solve_wit_3 : qcp_p_vredmax_partial_solve_wit_3.
Proof.
  unfold qcp_p_vredmax_partial_solve_wit_3; intros.
  match goal with |- context[CharArray.undef_seg ?p i_2 16] =>
    sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_missing_i p i_2 i_2 16)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
End Checked_shim_vredmax.
