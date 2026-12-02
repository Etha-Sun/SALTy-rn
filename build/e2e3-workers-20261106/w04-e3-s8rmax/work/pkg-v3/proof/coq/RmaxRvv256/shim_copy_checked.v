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
From RmaxRvv256 Require Import shim_copy_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Module Checked_shim_copy : shim_copy_goal.VC_Correct.
Include CheckedRmaxChar.
Include CheckedMod1.
Lemma proof_of_qcp_p_copy_vint8m8_t_safety_wit_1 : qcp_p_copy_vint8m8_t_safety_wit_1.
Proof. unfold qcp_p_copy_vint8m8_t_safety_wit_1; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_copy_vint8m8_t_safety_wit_2 : qcp_p_copy_vint8m8_t_safety_wit_2.
Proof. unfold qcp_p_copy_vint8m8_t_safety_wit_2; intros; entailer!; try (unfold INT_MAX, INT_MIN; simpl; lia). Qed.
Lemma proof_of_qcp_p_copy_vint8m8_t_entail_wit_1 : qcp_p_copy_vint8m8_t_entail_wit_1.
Proof.
  unfold qcp_p_copy_vint8m8_t_entail_wit_1; left; intros.
  match goal with |- _ ** CharArray.full ?p ?n ?l |-- _ => prop_apply (CharArray.full_Zlength p n l) end.
  Intros.
  rewrite <- (rv_copy_init V W 256) by assumption.
  entailer!.
  all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_copy_vint8m8_t_entail_wit_2 : qcp_p_copy_vint8m8_t_entail_wit_2.
Proof.
  unfold qcp_p_copy_vint8m8_t_entail_wit_2; left; intros.
  match goal with |- CharArray.full ?p ?n ?l ** _ |-- _ => prop_apply (CharArray.full_Zlength p n l) end.
  match goal with |- _ ** CharArray.full ?p ?n ?l |-- _ => prop_apply (CharArray.full_Zlength p n l) end.
  Intros.
  match goal with H1 : Zlength (replace_Znth _ _ _) = _ |- _ => rewrite Zlength_replace_Znth in H1 end.
  assert (HW : 256 <= Zlength W) by (eapply (rv_copy_len V W 256 i); [eassumption | lia | eassumption]).
  rewrite (rv_copy_step V W 256 i) by (try assumption; lia).
  entailer!.
  all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_copy_vint8m8_t_return_wit_1 : qcp_p_copy_vint8m8_t_return_wit_1.
Proof.
  unfold qcp_p_copy_vint8m8_t_return_wit_1; left; intros.
  match goal with |- CharArray.full ?p ?n ?l ** _ |-- _ => prop_apply (CharArray.full_Zlength p n l) end.
  Intros.
  assert (Hi : i = 256) by lia. subst i.
  rewrite rv_copy_final by assumption.
  entailer!.
Qed.
Lemma proof_of_qcp_p_copy_vint8m8_t_partial_solve_wit_1 : qcp_p_copy_vint8m8_t_partial_solve_wit_1.
Proof.
  unfold qcp_p_copy_vint8m8_t_partial_solve_wit_1; intros.
  match goal with |- CharArray.full ?p ?n ?l ** _ |-- _ =>
    sep_apply_l_atomic (CharArray.full_split_to_missing_i p i n l 0)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
Qed.
Lemma proof_of_qcp_p_copy_vint8m8_t_partial_solve_wit_2 : qcp_p_copy_vint8m8_t_partial_solve_wit_2.
Proof.
  unfold qcp_p_copy_vint8m8_t_partial_solve_wit_2; intros.
  match goal with |- _ ** CharArray.full ?p ?n ?l |-- _ =>
    sep_apply_l_atomic (CharArray.full_split_to_missing_i p i n l 0)
  end.
  - dump_pre_spatial. lia.
  - entailer!.
    all: try apply Z.rem_1_r.
all: try apply store_char_undef_store_char.
Qed.
End Checked_shim_copy.
