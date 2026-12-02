From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import SeparationLogic.
From C17Packw Require Import packw_strategy_goal.
From C17Neon Require Import NeonMatchFacts.
From C17Packw Require Import RvvProgress.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma packw_strategy1_correctness : packw_strategy1.
Proof. pre_process_default. Intros. subst. entailer!. Qed.

Lemma packw_strategy3_correctness : packw_strategy3.
Proof.
  pre_process_default. subst.
  match goal with Hnd:pw_map_nodup ?F, Hw:pw_window ?F ?p ?n |- _ =>
    pose proof (proj2 (c17_input_loan F p n Hnd Hw)) as Hr end.
  rewrite (logic_equiv_sepcon_comm (c17_input_rest F p n) (UIntArray.full p n (c17_input_values F p n))).
  sep_apply Hr. entailer!.
Qed.

Lemma packw_strategy2_correctness : packw_strategy2.
Proof.
  pre_process_default.
  match goal with Hnd:pw_map_nodup ?F, Hw:pw_window ?F ?p ?n |- _ =>
    pose proof (proj1 (c17_input_loan F p n Hnd Hw)) as Hr end.
  sep_apply Hr. entailer!.
  Intros_R. apply_sepcon_adjoint. Intros. subst. entailer!.
Qed.

Lemma packw_strategy4_correctness : packw_strategy4.
Proof.
  unfold packw_strategy4. intros threshold active p W m n O. Intros.
  unfold c17_store_cap in *.
  match goal with Hnd:NoDup ?W, Hw:(?lo <= ?a -> pw_write_window ?W ?p ?m) |- _ =>
    assert (HB:pw_write_window W p n) by
      (eapply c17_write_window_prefix; [apply Hw; lia|lia]);
    pose proof (c17_output_loan W O p n Hnd HB) as Hr end.
  sep_apply Hr. entailer!.
  apply_sepcon_adjoint. entailer!.
Qed.

Lemma packw_strategy5_correctness : packw_strategy5.
Proof.
  unfold packw_strategy5. intros threshold active p W m n O L. Intros.
  unfold c17_store_cap in *.
  match goal with Hnd:NoDup ?W, Hw:(?lo <= ?a -> pw_write_window ?W ?p ?m) |- _ =>
    assert (HB:pw_write_window W p n) by
      (eapply c17_write_window_prefix; [apply Hw; lia|lia]);
    pose proof (c17_output_return W O p n L Hnd HB) as Hr end.
  rewrite (logic_equiv_sepcon_comm (c17_output_rest W O p n) (UIntArray.full p n L)).
  sep_apply Hr. entailer!.
  apply_sepcon_adjoint. entailer!.
Qed.

Lemma packw_strategy6_correctness : packw_strategy6.
Proof.
  pre_process_default.
  match goal with Hnd:pw_map_nodup ?F, Hw:pw_window ?F ?p ?n |- _ =>
    pose proof (proj1 (pw_data_pop F p Hnd
      (c17_input_member F p n Hw ltac:(lia)))) as Hr end.
  sep_apply Hr. entailer!.
  Intros_R. apply_sepcon_adjoint. Intros. subst. entailer!.
Qed.

Lemma packw_strategy7_correctness : packw_strategy7.
Proof.
  pre_process_default. subst.
  match goal with Hnd:pw_map_nodup ?F, Hw:pw_window ?F ?p ?n |- _ =>
    pose proof (proj2 (pw_data_pop F p Hnd
      (c17_input_member F p n Hw ltac:(lia)))) as Hr end.
  rewrite (logic_equiv_sepcon_comm (pw_data_rest F p) (p#UInt|->pw_get F p)).
  sep_apply Hr. entailer!.
Qed.

Lemma packw_strategy8_correctness : packw_strategy8.
Proof.
  pre_process_default.
  match goal with Hnd:NoDup ?W,
    Hw:c17_store_cap ?W ?p ?a ?lo ?m, O:PWOutput |- _ =>
    pose proof (c17_output_member W p a lo m Hw ltac:(lia) ltac:(lia)) as Hp;
    pose proof (proj1 (pw_output_loan W O p Hnd Hp)) as Hr end.
  sep_apply Hr. sep_apply pw_output_forget_cell. entailer!.
  apply_sepcon_adjoint. entailer!.
Qed.

Lemma packw_strategy9_correctness : packw_strategy9.
Proof.
  pre_process_default.
  match goal with Hnd:NoDup ?W, Hw:c17_store_cap ?W ?p ?a ?lo ?m |-
    context[pw_output_put ?O p ?v] =>
    pose proof (c17_output_member W p a lo m Hw ltac:(lia) ltac:(lia)) as Hp;
    pose proof (pw_output_writeback W O p v Hnd Hp) as Hr;
    rewrite (logic_equiv_sepcon_comm (pw_output_rest W O p) (p#UInt|->v))
  end.
  unfold pw_output_rest. sep_apply Hr. entailer!.
Qed.

Lemma packw_strategy10_correctness : packw_strategy10.
Proof.
  pre_process_default.
  sep_apply UIntArray.full_to_undef_full. entailer!.
Qed.

Lemma packw_strategy11_correctness : packw_strategy11.
Proof.
  pre_process_default. Intros. subst. entailer!.
  all: Intros_R; apply_sepcon_adjoint; Intros; subst; entailer!.
Qed.

Lemma packw_strategy12_correctness : packw_strategy12.
Proof. pre_process_default. Qed.

Lemma packw_strategy13_correctness : packw_strategy13.
Proof. pre_process_default. Intros. subst. entailer!.
 all: Intros_R; apply_sepcon_adjoint; Intros; subst; entailer!.
Qed.
Lemma packw_strategy14_correctness : packw_strategy14.
Proof. pre_process_default. Intros. subst. entailer!.
 unfold NeonLib.some_all. apply UIntArray.full_to_mixed_full.
Qed.
Lemma packw_strategy15_correctness : packw_strategy15.
Proof. pre_process_default. Intros. subst. entailer!.
 unfold c17_nones. apply UIntArray.undef_full_to_mixed_full.
Qed.
Lemma packw_strategy16_correctness : packw_strategy16.
Proof. pre_process_default. Intros. subst. entailer!.
 unfold NeonLib.some_all in *. apply UIntArray.mixed_full_to_full.
Qed.

Lemma packw_strategy17_correctness : packw_strategy17.
Proof. pre_process_default. Intros. unfold c17_bias_window in *. entailer!.
 all: Intros_R; apply_sepcon_adjoint; Intros; entailer!.
Qed.

Lemma packw_strategy18_correctness : packw_strategy18.
Proof. pre_process_default. Intros. unfold c17_bias_window in *. entailer!.
 all: Intros_R; apply_sepcon_adjoint; Intros; entailer!.
Qed.

Module CheckedStrategies : packw_Strategy_Correct.
  Definition packw_strategy1_correctness := packw_strategy1_correctness.
  Definition packw_strategy2_correctness := packw_strategy2_correctness.
  Definition packw_strategy3_correctness := packw_strategy3_correctness.
  Definition packw_strategy4_correctness := packw_strategy4_correctness.
  Definition packw_strategy5_correctness := packw_strategy5_correctness.
  Definition packw_strategy6_correctness := packw_strategy6_correctness.
  Definition packw_strategy7_correctness := packw_strategy7_correctness.
  Definition packw_strategy8_correctness := packw_strategy8_correctness.
  Definition packw_strategy9_correctness := packw_strategy9_correctness.
  Definition packw_strategy10_correctness := packw_strategy10_correctness.
  Definition packw_strategy11_correctness := packw_strategy11_correctness.
  Definition packw_strategy12_correctness := packw_strategy12_correctness.
  Definition packw_strategy13_correctness := packw_strategy13_correctness.
  Definition packw_strategy14_correctness := packw_strategy14_correctness.
  Definition packw_strategy15_correctness := packw_strategy15_correctness.
  Definition packw_strategy16_correctness := packw_strategy16_correctness.
  Definition packw_strategy17_correctness := packw_strategy17_correctness.
  Definition packw_strategy18_correctness := packw_strategy18_correctness.
End CheckedStrategies.

Print Assumptions packw_strategy1_correctness.
Print Assumptions packw_strategy2_correctness.
Print Assumptions packw_strategy3_correctness.
Print Assumptions packw_strategy4_correctness.
Print Assumptions packw_strategy5_correctness.
Print Assumptions packw_strategy6_correctness.
Print Assumptions packw_strategy7_correctness.
Print Assumptions packw_strategy8_correctness.
Print Assumptions packw_strategy9_correctness.
Print Assumptions packw_strategy10_correctness.
Print Assumptions packw_strategy11_correctness.
Print Assumptions packw_strategy12_correctness.

Print Assumptions packw_strategy13_correctness.
Print Assumptions packw_strategy14_correctness.
Print Assumptions packw_strategy15_correctness.
Print Assumptions packw_strategy16_correctness.

Print Assumptions packw_strategy17_correctness.

Print Assumptions packw_strategy18_correctness.
