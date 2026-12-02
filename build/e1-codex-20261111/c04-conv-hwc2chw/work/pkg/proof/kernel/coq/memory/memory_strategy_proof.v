From Coq Require Import ZArith Bool List String Psatz.
From NeonLib Require Import NeonLib.
From SimpleC.SL Require Import SeparationLogic.
From memory Require Import memory_strategy_goal.
From C04Spec Require Import Model Memory StructsNeon DomainFacts.
From C04Join Require Import OutputMemory OutputBridge OutputWindowsAll.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma loan_one_sound : memory_strategy1.
Proof.
  pre_process_default.
  assert (Hr : readable F p 1).
  { unfold readable. split; [lia|]. change (present F p /\ True). auto. }
  sep_apply (lend_array F p 1 Hr).
  split_pure_spatial.
  - cancel. Intros_r L. apply_sepcon_adjoint. entailer!. subst L. cancel.
  - dump_pre_spatial. assumption.
Qed.
Lemma restore_array_sound : memory_strategy2.
Proof.
 pre_process_default. try subst q; try subst m.
 match goal with H : ?values = snapshot _ _ _ |- _ => rewrite H end.
 sep_apply (return_array F p n). cancel.
Qed.
Lemma loan_weights_sound : memory_strategy3.
Proof.
  pre_process_default.
  assert (Hw : window F weights (112*((channels+3)/4))).
  { match goal with H : input_domain _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      unfold input_domain in H; tauto end. }
  pose proof (window_readable _ _ _ Hw) as Hr.
  sep_apply (lend_array F weights (112*((channels+3)/4)) Hr).
  split_pure_spatial.
  - cancel. Intros_r L. apply_sepcon_adjoint. entailer!. subst L. cancel.
  - dump_pre_spatial. assumption.
Qed.
Lemma loan_row_sound : memory_strategy4.
Proof.
 pre_process_default.
 assert (Hw:window F (row_base input zero H N row) (3*N+3)).
 { eapply domain_row_window; eassumption. }
 pose proof (window_readable _ _ _ Hw) as Hr.
 sep_apply (lend_array F (row_base input zero H N row) (3*N+3) Hr).
 split_pure_spatial.
 - cancel. Intros_r L. apply_sepcon_adjoint. entailer!. subst L. cancel.
 - dump_pre_spatial. assumption.
Qed.
Lemma restore_before_load_sound : memory_strategy5.
Proof.
 pre_process_default. try subst q; try subst m.
 match goal with H : ?values = snapshot _ _ _ |- _ => rewrite H end.
 sep_apply (return_array F p n). cancel.
 Intros_r a b c. apply_sepcon_adjoint. entailer!.
Qed.
Lemma vector_overwrite_sound : memory_strategy6.
Proof.
 pre_process_default.
 match goal with |- context[UIntArray.full ?base ?count ?values] =>
  sep_apply (UIntArray.full_to_undef_full base count values) end.
 cancel.
Qed.
Lemma lend_window_two : memory_strategy7.
Proof.
 pre_process_default.
 assert (Hwindow:NoDup W /\ forall j, 0<=j<n -> In (p+4*j) W) by assumption.
 destruct Hwindow as [Hnd Hwindow].
 assert (Hp:In p W).
 { replace p with (p+4*0) by ring. apply Hwindow. lia. }
 assert (Hnext:In (p+4) W).
 { replace (p+4) with (p+4*1) by ring. apply Hwindow. lia. }
 sep_apply (output_lend_two_framed W O p Hnd Hp Hnext).
 split_pure_spatial.
 - cancel. apply_sepcon_adjoint. entailer!.
 - entailer!.
Qed.
Lemma return_store_sound : memory_strategy8.
Proof. pre_process_default. apply return_store_two. Qed.

Lemma mixed_row_sound : memory_strategy9.
Proof.
 pre_process_default.
 assert (Hw:window F (row_base input zero H N row) (3*N+3)).
 { eapply domain_row_window; eassumption. }
 pose proof (window_readable _ _ _ Hw) as Hr.
 sep_apply (lend_array F (row_base input zero H N row) (3*N+3) Hr).
 sep_apply FloatArray.full_to_mixed_full.
 split_pure_spatial.
 - cancel. Intros_r S. apply_sepcon_adjoint. entailer!. subst S. unfold some_all. cancel.
 - dump_pre_spatial. assumption.
Qed.
Lemma mixed_return_sound : memory_strategy10.
Proof.
 pre_process_default. try subst q; try subst m.
 match goal with H : ?values = some_all (snapshot _ _ _) |- _ => rewrite H end.
 unfold some_all. sep_apply FloatArray.mixed_full_to_full.
 sep_apply (return_array F p n). cancel.
Qed.
Lemma mixed_weights_sound : memory_strategy11.
Proof.
 pre_process_default.
 assert (Hw:window F weights (112*((channels+3)/4))).
 { match goal with H : input_domain _ _ _ _ _ _ _ _ _ _ _ |- _ => unfold input_domain in H; tauto end. }
 pose proof (window_readable _ _ _ Hw) as Hr.
 sep_apply (lend_array F weights (112*((channels+3)/4)) Hr).
 sep_apply FloatArray.full_to_mixed_full.
 split_pure_spatial.
 - cancel. Intros_r S. apply_sepcon_adjoint. entailer!. subst S. unfold some_all. cancel.
 - dump_pre_spatial. assumption.
Qed.
From C04Lane Require Import OutputLane.
Lemma lend_lane_sound : memory_strategy12.
Proof.
 pre_process_default.
 sep_apply (lend_window_one W O p n H H0).
 split_pure_spatial.
 - cancel. apply_sepcon_adjoint. entailer!.
 - entailer!.
Qed.
Lemma return_lane_sound : memory_strategy13.
Proof. pre_process_default. apply return_store_lane. Qed.
Module Checked : memory_Strategy_Correct.
Definition memory_strategy12_correctness := lend_lane_sound.
Definition memory_strategy13_correctness := return_lane_sound.
Definition memory_strategy1_correctness := loan_one_sound.
Definition memory_strategy2_correctness := restore_array_sound.
Definition memory_strategy3_correctness := loan_weights_sound.
Definition memory_strategy4_correctness := loan_row_sound.
Definition memory_strategy5_correctness := restore_before_load_sound.
Definition memory_strategy6_correctness := vector_overwrite_sound.
Definition memory_strategy7_correctness := lend_window_two.
Definition memory_strategy8_correctness := return_store_sound.
Definition memory_strategy9_correctness := mixed_row_sound.
Definition memory_strategy10_correctness := mixed_return_sound.
Definition memory_strategy11_correctness := mixed_weights_sound.
End Checked.
Print Assumptions Checked.memory_strategy1_correctness.
Print Assumptions Checked.memory_strategy2_correctness.
Print Assumptions Checked.memory_strategy3_correctness.
Print Assumptions Checked.memory_strategy4_correctness.
Print Assumptions Checked.memory_strategy5_correctness.
Print Assumptions Checked.memory_strategy6_correctness.
Print Assumptions Checked.memory_strategy7_correctness.
Print Assumptions Checked.memory_strategy8_correctness.
Print Assumptions Checked.memory_strategy9_correctness.
Print Assumptions Checked.memory_strategy10_correctness.
Print Assumptions Checked.memory_strategy11_correctness.
Print Assumptions Checked.memory_strategy12_correctness.
Print Assumptions Checked.memory_strategy13_correctness.
