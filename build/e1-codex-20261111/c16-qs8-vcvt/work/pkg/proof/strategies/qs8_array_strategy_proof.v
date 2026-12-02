From Coq Require Import ZArith List Lia String Psatz Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic.
From Qs8Strategy Require Import qs8_array_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.
Lemma qs8_array_strategy21_correctness : qs8_array_strategy21.
Proof.
  pre_process_default.
  Intros_p H1. subst l2. subst. cancel.
Qed.
Lemma qs8_array_strategy23_correctness : qs8_array_strategy23.
Proof.
  pre_process_default.
  Intros_p H1. subst l. rewrite CharArray.full_empty. entailer!.
Qed.
Lemma qs8_array_strategy24_correctness : qs8_array_strategy24.
Proof.
  pre_process_default. subst. cancel.
Qed.
Lemma qs8_array_strategy26_correctness : qs8_array_strategy26.
Proof.
  pre_process_default. subst n. rewrite CharArray.undef_full_empty. entailer!.
Qed.
Lemma qs8_array_strategy30_correctness : qs8_array_strategy30.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength p n l).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. rewrite <- H. apply Zlength_nonneg.
Qed.
Lemma qs8_array_strategy22_correctness : qs8_array_strategy22.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (CharArray.full_split_to_full p m n l).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l2. apply_sepcon_adjoint. entailer!.
Qed.
Lemma qs8_array_strategy25_correctness : qs8_array_strategy25.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (CharArray.undef_full_split_to_undef_full p m n).
  - dump_pre_spatial. lia.
  - cancel. apply_sepcon_adjoint. entailer!.
Qed.
Lemma qs8_array_strategy29_correctness : qs8_array_strategy29.
Proof.
  pre_process_default. subst q.
  replace n2 with (n - n1) by lia.
  sep_apply_l_atomic (CharArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l. apply_sepcon_adjoint. entailer!.
Qed.
Lemma qs8_array_strategy27_correctness : qs8_array_strategy27.
Proof.
  pre_process_default. subst n.
  prop_apply (CharArray.full_Zlength p 0 l). Intros.
  assert (l = nil) by (destruct l; [reflexivity | simpl in H; rewrite Zlength_cons in H; pose proof (Zlength_nonneg l); lia]).
  subst l. rewrite CharArray.full_empty. entailer!.
Qed.
Lemma qs8_array_strategy28_correctness : qs8_array_strategy28.
Proof.
  pre_process_default. subst n. rewrite CharArray.undef_full_empty. entailer!.
Qed.

Lemma qs8_array_strategy41_correctness : qs8_array_strategy41.
Proof. pre_process_default. subst. sep_apply (UCharArray.full_to_undef_full p m l). cancel. Qed.

Lemma qs8_array_strategy42_correctness : qs8_array_strategy42.
Proof. pre_process_default. subst. sep_apply (UShortArray.full_to_undef_full p m l). cancel. Qed.

Lemma qs8_array_strategy43_correctness : qs8_array_strategy43.
Proof. pre_process_default. subst. sep_apply (UIntArray.full_to_undef_full p m l). cancel. Qed.
