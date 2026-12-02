Require Import Coq.ZArith.ZArith Coq.micromega.Psatz.
From CmpLogic Require Import CmpLogic.
From VsigCmp Require Import cmp_strategy_goal cmp_strategy_proof comparator_goal.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Ltac obs_tac :=
  pre_process; unfold bit_same in *; subst; unfold returned_one in *; entailer!; try reflexivity;
  exfalso; eauto using same_bits_ne_left_self_eq_false, same_bits_ne_right_self_eq_false.

Module CheckedComparator : comparator_goal.VC_Correct.
Include CheckedCmpStrategies.
Lemma proof_of_qcp_vsig_read_return_wit_1 : qcp_vsig_read_return_wit_1.
Proof.
  unfold qcp_vsig_read_return_wit_1; right; intros i_pre n_pre p_pre contents __default_fp32 Hpos Hnonneg Hlt.
  unfold StoreFloatAsElement.storeA.
  sep_apply_l_atomic
    (FloatArray.missing_i_merge_to_seg p_pre 0 i_pre n_pre
      (Znth i_pre contents __default_fp32) contents).
  - dump_pre_spatial. lia.
  - replace (i_pre - 0) with i_pre by lia.
    rewrite replace_Znth_Znth. cancel.
Qed.
Lemma proof_of_qcp_vsig_read_partial_solve_wit_1 : qcp_vsig_read_partial_solve_wit_1.
Proof.
  unfold qcp_vsig_read_partial_solve_wit_1; intros i_pre n_pre out_pre p_pre contents __default_fp32 Hpos Hnonneg Hlt.
  sep_apply_l_atomic (FloatArray.full_split_to_missing_i p_pre i_pre n_pre contents __default_fp32).
  - dump_pre_spatial. lia.
  - unfold StoreFloatAsElement.storeA. entailer!.
Qed.
Lemma proof_of_preserve_float_return_wit_1 : preserve_float_return_wit_1.
Proof. unfold preserve_float_return_wit_1; try left; obs_tac. Qed.
Lemma proof_of_check_observation_safety_wit_1 : check_observation_safety_wit_1.
Proof. unfold check_observation_safety_wit_1; try left; obs_tac. Qed.
Lemma proof_of_check_observation_safety_wit_2 : check_observation_safety_wit_2.
Proof. unfold check_observation_safety_wit_2; try left; obs_tac. Qed.
Lemma proof_of_check_observation_safety_wit_3 : check_observation_safety_wit_3.
Proof. unfold check_observation_safety_wit_3; try left; obs_tac. Qed.
Lemma proof_of_check_observation_safety_wit_4 : check_observation_safety_wit_4.
Proof. unfold check_observation_safety_wit_4; try left; obs_tac. Qed.
Lemma proof_of_check_observation_return_wit_1 : check_observation_return_wit_1.
Proof. unfold check_observation_return_wit_1; try left; obs_tac. Qed.
Lemma proof_of_check_observation_return_wit_2 : check_observation_return_wit_2.
Proof. unfold check_observation_return_wit_2; try left; obs_tac. Qed.
Lemma proof_of_check_observation_return_wit_3 : check_observation_return_wit_3.
Proof. unfold check_observation_return_wit_3; try left; obs_tac. Qed.
Lemma proof_of_check_observation_return_wit_4 : check_observation_return_wit_4.
Proof. unfold check_observation_return_wit_4; try left; obs_tac. Qed.
Lemma proof_of_check_observation_partial_solve_wit_1 : check_observation_partial_solve_wit_1.
Proof. unfold check_observation_partial_solve_wit_1; try left; obs_tac. Qed.
Lemma proof_of_check_observation_partial_solve_wit_2 : check_observation_partial_solve_wit_2.
Proof. unfold check_observation_partial_solve_wit_2; try left; obs_tac. Qed.
Lemma proof_of_check_observation_partial_solve_wit_3 : check_observation_partial_solve_wit_3.
Proof. unfold check_observation_partial_solve_wit_3; try left; obs_tac. Qed.
Lemma proof_of_check_observation_partial_solve_wit_4 : check_observation_partial_solve_wit_4.
Proof. unfold check_observation_partial_solve_wit_4; try left; obs_tac. Qed.
Lemma proof_of_same_lane_return_wit_1 : same_lane_return_wit_1.
Proof. unfold same_lane_return_wit_1; try left; obs_tac. Qed.
Lemma proof_of_same_lane_partial_solve_wit_1_pure : same_lane_partial_solve_wit_1_pure.
Proof. pre_process. Qed.
Lemma proof_of_same_lane_partial_solve_wit_1 : same_lane_partial_solve_wit_1.
Proof. unfold same_lane_partial_solve_wit_1, same_lane_partial_solve_wit_1_aux. intros _. pre_process. Qed.
Lemma proof_of_compare_outputs_safety_wit_1 : compare_outputs_safety_wit_1.
Proof. unfold compare_outputs_safety_wit_1; try left; pre_process; unfold FloatArray.full; entailer!. Qed.
Lemma proof_of_compare_outputs_safety_wit_2 : compare_outputs_safety_wit_2.
Proof. unfold compare_outputs_safety_wit_2; try left; pre_process; unfold FloatArray.full; entailer!. Qed.
Lemma proof_of_compare_outputs_safety_wit_3 : compare_outputs_safety_wit_3.
Proof. unfold compare_outputs_safety_wit_3; try left; pre_process; unfold FloatArray.full; entailer!. Qed.
Lemma proof_of_compare_outputs_entail_wit_1 : compare_outputs_entail_wit_1.
Proof. unfold compare_outputs_entail_wit_1; left; intros right_pre left_pre n_pre rs ls Hpos Hbound Hrelated.
  prop_apply (FloatArray.full_Zlength left_pre n_pre ls).
  Intros_p Hlen. entailer!. Qed.
Lemma proof_of_compare_outputs_entail_wit_2 : compare_outputs_entail_wit_2.
Proof. unfold compare_outputs_entail_wit_2; try left; pre_process; unfold FloatArray.full; entailer!. Qed.
Lemma proof_of_compare_outputs_return_wit_1 : compare_outputs_return_wit_1.
Proof. unfold compare_outputs_return_wit_1; try left; pre_process; unfold FloatArray.full; entailer!. Qed.
Lemma proof_of_compare_outputs_partial_solve_wit_1_pure : compare_outputs_partial_solve_wit_1_pure.
Proof. unfold compare_outputs_partial_solve_wit_1_pure; try left; pre_process; unfold FloatArray.full; entailer!. Qed.
Lemma proof_of_compare_outputs_partial_solve_wit_1 : compare_outputs_partial_solve_wit_1.
Proof. unfold compare_outputs_partial_solve_wit_1, compare_outputs_partial_solve_wit_1_aux; intro _H; try left; pre_process; unfold FloatArray.full; entailer!. Qed.
Lemma proof_of_compare_outputs_partial_solve_wit_2_pure : compare_outputs_partial_solve_wit_2_pure.
Proof. unfold compare_outputs_partial_solve_wit_2_pure; try left; pre_process; unfold FloatArray.full; entailer!. Qed.
Lemma proof_of_compare_outputs_partial_solve_wit_2 : compare_outputs_partial_solve_wit_2.
Proof. unfold compare_outputs_partial_solve_wit_2, compare_outputs_partial_solve_wit_2_aux; intro _H; try left; pre_process; unfold FloatArray.full; entailer!. Qed.
Lemma proof_of_compare_outputs_partial_solve_wit_3_pure : compare_outputs_partial_solve_wit_3_pure.
Proof. unfold compare_outputs_partial_solve_wit_3_pure; try left; pre_process; unfold FloatArray.full; entailer!;
    eapply related_Znth; [eassumption | rewrite <- Zlength_correct; lia]. Qed.
Lemma proof_of_compare_outputs_partial_solve_wit_3 : compare_outputs_partial_solve_wit_3.
Proof. unfold compare_outputs_partial_solve_wit_3, compare_outputs_partial_solve_wit_3_aux; intro _H; try left; pre_process; unfold FloatArray.full; entailer!;
    eapply related_Znth; [eassumption | rewrite <- Zlength_correct; lia]. Qed.
End CheckedComparator.
