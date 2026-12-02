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
From RmaxRvv256 Require Import shim_vmax_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Module Checked_shim_vmax : shim_vmax_goal.VC_Correct.
Include CheckedRmaxChar.
Include CheckedMod1.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_safety_wit_1 : qcp_p_vmax_vv_i8m8_tu_safety_wit_1.
Proof. unfold qcp_p_vmax_vv_i8m8_tu_safety_wit_1; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_safety_wit_2 : qcp_p_vmax_vv_i8m8_tu_safety_wit_2.
Proof. unfold qcp_p_vmax_vv_i8m8_tu_safety_wit_2; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_entail_wit_1 : qcp_p_vmax_vv_i8m8_tu_entail_wit_1.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_entail_wit_1; right; intros; entailer!.
  all: try apply Z.rem_1_r.
  all: try apply rv_sublist_0_0.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_entail_wit_2_1 : qcp_p_vmax_vv_i8m8_tu_entail_wit_2_1.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_entail_wit_2_1; left; intros a3 a2 a1 a0 r Yv Mv i; intros.
  zl_of Mv. Intros.
  rewrite <- (rv_vmax_app Mv Yv a3 i 256 (Znth i Yv 0))
    by (try assumption; try lia; destruct (Z_lt_dec i a3); unfold zmax; lia).
  entailer!.
  all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_entail_wit_2_2 : qcp_p_vmax_vv_i8m8_tu_entail_wit_2_2.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_entail_wit_2_2; left; intros a3 a2 a1 a0 r Yv Mv i; intros.
  zl_of Mv. Intros.
  rewrite <- (rv_vmax_app Mv Yv a3 i 256 (Znth i Mv 0))
    by (try assumption; try lia; destruct (Z_lt_dec i a3); unfold zmax; lia).
  entailer!.
  all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_entail_wit_2_3 : qcp_p_vmax_vv_i8m8_tu_entail_wit_2_3.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_entail_wit_2_3; left; intros a3 a2 a1 a0 r Yv Mv i; intros.
  zl_of Mv. Intros.
  rewrite <- (rv_vmax_app Mv Yv a3 i 256 (Znth i Mv 0))
    by (try assumption; try lia; destruct (Z_lt_dec i a3); unfold zmax; lia).
  entailer!.
  all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_return_wit_1 : qcp_p_vmax_vv_i8m8_tu_return_wit_1.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_return_wit_1; left; intros a3 a2 a1 a0 r Yv Mv i; intros.
  zl_of Mv. Intros.
  assert (Hi : i = 256) by lia. subst i.
  rewrite (rv_vmax_full Mv Yv a3 256) by assumption.
  match goal with |- context[CharArray.undef_seg ?p ?a ?a] => rewrite (CharArray.undef_seg_empty p a) end.
  entailer!.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_1 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_1.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_1; intros a3 a2 a1 a0 r Yv Mv i; intros.
  match goal with |- context[CharArray.full ?p 256 Mv] =>
    sep_apply_l_atomic (CharArray.full_split_to_missing_i p i 256 Mv 0)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_2 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_2.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_2; intros a3 a2 a1 a0 r Yv Mv i; intros.
  match goal with |- context[CharArray.full ?p 256 Yv] =>
    sep_apply_l_atomic (CharArray.full_split_to_missing_i p i 256 Yv 0)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_3 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_3.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_3; intros.
  match goal with |- context[CharArray.undef_seg ?p i 256] =>
    sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_missing_i p i i 256)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_4 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_4.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_4; intros.
  match goal with |- context[CharArray.undef_seg ?p i 256] =>
    sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_missing_i p i i 256)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_5 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_5.
Proof.
  unfold qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_5; intros.
  match goal with |- context[CharArray.undef_seg ?p i 256] =>
    sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_missing_i p i i 256)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
End Checked_shim_vmax.
