From Coq Require Import ZArith Bool List String Psatz.
From NeonLib Require Import NeonLib.
From SimpleC.SL Require Import SeparationLogic.
From bmemory Require Import bmemory_strategy_goal.
From C04Rvv Require Import CellRead.
From C04Spec Require Import Model Memory StructsNeon DomainFacts.
From C04Join Require Import OutputMemory OutputBridge OutputWindowsAll.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma loan_one_sound : bmemory_strategy1.
Proof.
  pre_process_default.
  assert (Hr : readable F p 1).
  { unfold readable. split; [lia|]. change (present F p /\ True). auto. }
  sep_apply (lend_array F p 1 Hr).
  split_pure_spatial.
  - cancel. Intros_r L. apply_sepcon_adjoint. entailer!. subst L. cancel.
  - dump_pre_spatial. assumption.
Qed.
Lemma restore_array_sound : bmemory_strategy2.
Proof.
 pre_process_default. try subst q; try subst m.
 match goal with H : ?values = snapshot _ _ _ |- _ => rewrite H end.
 sep_apply (return_array F p n). cancel.
Qed.
Lemma loan_weights_sound : bmemory_strategy3.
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
Lemma loan_row_sound : bmemory_strategy4.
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
Lemma restore_before_load_sound : bmemory_strategy5.
Proof.
 pre_process_default. try subst q; try subst m.
 match goal with H : ?values = snapshot _ _ _ |- _ => rewrite H end.
 sep_apply (return_array F p n). cancel.
 Intros_r a b c. apply_sepcon_adjoint. entailer!.
Qed.
Lemma vector_overwrite_sound : bmemory_strategy6.
Proof.
 pre_process_default.
 match goal with |- context[UIntArray.full ?base ?count ?values] =>
  sep_apply (UIntArray.full_to_undef_full base count values) end.
 cancel.
Qed.
Lemma lend_window_two : bmemory_strategy7.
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
Lemma return_store_sound : bmemory_strategy8.
Proof. pre_process_default. apply return_store_two. Qed.

Lemma mixed_row_sound : bmemory_strategy9.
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
Lemma mixed_return_sound : bmemory_strategy10.
Proof.
 pre_process_default. try subst q; try subst m.
 match goal with H : ?values = some_all (snapshot _ _ _) |- _ => rewrite H end.
 unfold some_all. sep_apply FloatArray.mixed_full_to_full.
 sep_apply (return_array F p n). cancel.
Qed.
Lemma mixed_weights_sound : bmemory_strategy11.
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
Lemma lend_lane_sound : bmemory_strategy12.
Proof.
 pre_process_default.
 sep_apply (lend_window_one W O p n H H0).
 split_pure_spatial.
 - cancel. apply_sepcon_adjoint. entailer!.
 - entailer!.
Qed.
Lemma return_lane_sound : bmemory_strategy13.
Proof. pre_process_default. apply return_store_lane. Qed.
Lemma scalar_lend_sound : bmemory_strategy14.
Proof.
 pre_process_default.
 assert (HP:present F p) by assumption.
 sep_apply (scalar_cell_lend F p HP).
 split_pure_spatial.
 - cancel;Intros_r v;apply_sepcon_adjoint;entailer!;subst v;cancel.
 - entailer!.
Qed.
Lemma scalar_return_sound : bmemory_strategy15.
Proof. pre_process_default;sep_apply(scalar_cell_return F p);entailer!. Qed.
Lemma scalar_restore_before_read : bmemory_strategy16.
Proof.
 pre_process_default;sep_apply(scalar_cell_return F p);cancel.
 Intros_r target wanted;apply_sepcon_adjoint;entailer!.
Qed.
From C04Rvv Require Import RowPrefixFacts OutputSpan.
Lemma loan_b_prefix_sound : bmemory_strategy17.
Proof.
 pre_process_default.
 assert(HH:0<H) by(unfold input_domain in *;tauto).
 assert(HN:0<N) by(unfold input_domain in *;tauto).
 assert(HR:readable F (row_base input zero H N row-12)(3*N+6)).
 { apply b_row_prefix_readable;assumption. }
 sep_apply(lend_array F (row_base input zero H N row-12)(3*N+6) HR).
 split_pure_spatial.
 - cancel. Intros_r L. apply_sepcon_adjoint. entailer!. subst L. cancel.
 - entailer!.
Qed.
Lemma lend_vector_sound : bmemory_strategy18.
Proof.
 pre_process_default.
 sep_apply(lend_output_window_span W O p remaining count H ltac:(lia)).
 split_pure_spatial;[cancel;apply_sepcon_adjoint;entailer!|entailer!].
Qed.
Lemma return_vector_sound : bmemory_strategy19.
Proof. pre_process_default;apply return_vector_span. Qed.
Lemma return_before_vector_sound : bmemory_strategy20.
Proof.
 pre_process_default;sep_apply(return_vector_span W O p n V);cancel.
 Intros_r a b;apply_sepcon_adjoint;entailer!.
Qed.
Lemma scalar_before_array_sound : bmemory_strategy21.
Proof.
 pre_process_default;sep_apply(scalar_cell_return F p);cancel.
 Intros_r a b c;apply_sepcon_adjoint;entailer!.
Qed.
Lemma array_before_scalar_sound : bmemory_strategy22.
Proof.
 pre_process_default;sep_apply(return_array F p n);cancel.
 Intros_r a b;apply_sepcon_adjoint;entailer!.
Qed.
Lemma window_scalar_sound : bmemory_strategy23.
Proof.
 pre_process_default.
 change (@sizeof_front_end_type FET_float) with 4 in *.
 assert(HP:present F(b+i*4)).
 { assert(HREAD:forall j,0<=j<n->present F(b+4*j)) by(unfold window in *;tauto).
   replace(b+i*4)with(b+4*i)by ring;apply HREAD;lia. }
 sep_apply(scalar_cell_lend F (b+i*4) HP).
 split_pure_spatial.
 - cancel;Intros_r v;apply_sepcon_adjoint;entailer!;subst v;cancel.
 - entailer!.
Qed.
Module Checked : bmemory_Strategy_Correct.
Definition bmemory_strategy23_correctness := window_scalar_sound.
Definition bmemory_strategy17_correctness := loan_b_prefix_sound.
Definition bmemory_strategy18_correctness := lend_vector_sound.
Definition bmemory_strategy19_correctness := return_vector_sound.
Definition bmemory_strategy20_correctness := return_before_vector_sound.
Definition bmemory_strategy21_correctness := scalar_before_array_sound.
Definition bmemory_strategy22_correctness := array_before_scalar_sound.
Definition bmemory_strategy16_correctness := scalar_restore_before_read.
Definition bmemory_strategy14_correctness := scalar_lend_sound.
Definition bmemory_strategy15_correctness := scalar_return_sound.
Definition bmemory_strategy12_correctness := lend_lane_sound.
Definition bmemory_strategy13_correctness := return_lane_sound.
Definition bmemory_strategy1_correctness := loan_one_sound.
Definition bmemory_strategy2_correctness := restore_array_sound.
Definition bmemory_strategy3_correctness := loan_weights_sound.
Definition bmemory_strategy4_correctness := loan_row_sound.
Definition bmemory_strategy5_correctness := restore_before_load_sound.
Definition bmemory_strategy6_correctness := vector_overwrite_sound.
Definition bmemory_strategy7_correctness := lend_window_two.
Definition bmemory_strategy8_correctness := return_store_sound.
Definition bmemory_strategy9_correctness := mixed_row_sound.
Definition bmemory_strategy10_correctness := mixed_return_sound.
Definition bmemory_strategy11_correctness := mixed_weights_sound.
End Checked.
Print Assumptions Checked.bmemory_strategy1_correctness.
Print Assumptions Checked.bmemory_strategy2_correctness.
Print Assumptions Checked.bmemory_strategy3_correctness.
Print Assumptions Checked.bmemory_strategy4_correctness.
Print Assumptions Checked.bmemory_strategy5_correctness.
Print Assumptions Checked.bmemory_strategy6_correctness.
Print Assumptions Checked.bmemory_strategy7_correctness.
Print Assumptions Checked.bmemory_strategy8_correctness.
Print Assumptions Checked.bmemory_strategy9_correctness.
Print Assumptions Checked.bmemory_strategy10_correctness.
Print Assumptions Checked.bmemory_strategy11_correctness.
Print Assumptions Checked.bmemory_strategy12_correctness.
Print Assumptions Checked.bmemory_strategy13_correctness.

Print Assumptions Checked.bmemory_strategy14_correctness.
Print Assumptions Checked.bmemory_strategy15_correctness.

Print Assumptions Checked.bmemory_strategy16_correctness.

Print Assumptions Checked.bmemory_strategy17_correctness.
Print Assumptions Checked.bmemory_strategy18_correctness.
Print Assumptions Checked.bmemory_strategy19_correctness.
Print Assumptions Checked.bmemory_strategy20_correctness.
Print Assumptions Checked.bmemory_strategy21_correctness.
Print Assumptions Checked.bmemory_strategy22_correctness.

Print Assumptions Checked.bmemory_strategy23_correctness.
