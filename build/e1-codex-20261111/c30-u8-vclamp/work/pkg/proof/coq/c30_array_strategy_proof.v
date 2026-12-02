Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From C30Strategies Require Import c30_array_strategy_goal.
Import Snaive_C_Rules64.
From SimpleC.SL Require Import Mem.
From AUXLib Require Import ListLib.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma c30_array_strategy1_correctness : c30_array_strategy1.
Proof.
  pre_process_default.
  Intros_p H1. subst l2. subst. cancel.
Qed.
Lemma c30_array_strategy3_correctness : c30_array_strategy3.
Proof.
  pre_process_default.
  Intros_p H1. subst l. rewrite UCharArray.full_empty. entailer!.
Qed.
Lemma c30_array_strategy4_correctness : c30_array_strategy4.
Proof.
  pre_process_default. subst. cancel.
Qed.
Lemma c30_array_strategy6_correctness : c30_array_strategy6.
Proof.
  pre_process_default. subst n. rewrite UCharArray.undef_full_empty. entailer!.
Qed.
Lemma c30_array_strategy10_correctness : c30_array_strategy10.
Proof.
  pre_process_default.
  prop_apply (UCharArray.full_Zlength p n l).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. rewrite <- H. apply Zlength_nonneg.
Qed.
Lemma c30_array_strategy2_correctness : c30_array_strategy2.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (UCharArray.full_split_to_full p m n l).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l2. apply_sepcon_adjoint. entailer!.
Qed.
Lemma c30_array_strategy5_correctness : c30_array_strategy5.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (UCharArray.undef_full_split_to_undef_full p m n).
  - dump_pre_spatial. lia.
  - cancel. apply_sepcon_adjoint. entailer!.
Qed.
Lemma c30_array_strategy9_correctness : c30_array_strategy9.
Proof.
  pre_process_default. subst q.
  replace n2 with (n - n1) by lia.
  sep_apply_l_atomic (UCharArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l. apply_sepcon_adjoint. entailer!.
Qed.
Lemma c30_array_strategy7_correctness : c30_array_strategy7.
Proof.
  pre_process_default. subst n.
  prop_apply (UCharArray.full_Zlength p 0 l). Intros.
  assert (l = nil) by (destruct l; [reflexivity | simpl in H; rewrite Zlength_cons in H; pose proof (Zlength_nonneg l); lia]).
  subst l. rewrite UCharArray.full_empty. entailer!.
Qed.
Lemma c30_array_strategy8_correctness : c30_array_strategy8.
Proof.
  pre_process_default. subst n. rewrite UCharArray.undef_full_empty. entailer!.
Qed.
Lemma c30_array_strategy11_correctness : c30_array_strategy11.
Proof.
  pre_process_default. subst.
  sep_apply (UIntArray.full_to_undef_full p n2 l). cancel.
Qed.

Lemma c30_array_strategy12_correctness : c30_array_strategy12.
Proof. pre_process_default. sep_apply (UCharArray.full_to_undef_full p n l). cancel. Qed.

Lemma c30_array_strategy13_correctness : c30_array_strategy13.
Proof. pre_process_default. replace (p + i * sizeof(UCHAR) + j * sizeof(UCHAR)) with (p + (i+j) * sizeof(UCHAR)) by ring. cancel. Qed.
Lemma c30_array_strategy14_correctness : c30_array_strategy14.
Proof. pre_process_default. replace (p + i * sizeof(UCHAR) + j * sizeof(UCHAR)) with (p + (i+j) * sizeof(UCHAR)) by ring. cancel. Qed.
