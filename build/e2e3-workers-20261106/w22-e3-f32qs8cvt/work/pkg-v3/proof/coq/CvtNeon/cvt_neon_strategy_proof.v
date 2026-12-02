Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From CvtNeon Require Import cvt_neon_strategy_goal.
Import Snaive_C_Rules64.
Require Import CvtLanes.LaneBase.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma cvt_neon_strategy1_correctness : cvt_neon_strategy1.
Proof.
  pre_process_default.
  Intros_p H1. subst l2. subst. cancel.
Qed.
Lemma cvt_neon_strategy3_correctness : cvt_neon_strategy3.
Proof.
  pre_process_default.
  Intros_p H1. subst l. rewrite FloatArray.full_empty. entailer!.
Qed.
Lemma cvt_neon_strategy4_correctness : cvt_neon_strategy4.
Proof.
  pre_process_default. subst. cancel.
Qed.
Lemma cvt_neon_strategy6_correctness : cvt_neon_strategy6.
Proof.
  pre_process_default. subst n. rewrite FloatArray.undef_full_empty. entailer!.
Qed.
Lemma cvt_neon_strategy10_correctness : cvt_neon_strategy10.
Proof.
  pre_process_default.
  prop_apply (FloatArray.full_Zlength p n l).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. rewrite <- H. apply Zlength_nonneg.
Qed.
Lemma cvt_neon_strategy2_correctness : cvt_neon_strategy2.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (FloatArray.full_split_to_full p m n l).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l2. apply_sepcon_adjoint. entailer!.
Qed.
Lemma cvt_neon_strategy5_correctness : cvt_neon_strategy5.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (FloatArray.undef_full_split_to_undef_full p m n).
  - dump_pre_spatial. lia.
  - cancel. apply_sepcon_adjoint. entailer!.
Qed.
Lemma cvt_neon_strategy9_correctness : cvt_neon_strategy9.
Proof.
  pre_process_default. subst q.
  replace n2 with (n - n1) by lia.
  sep_apply_l_atomic (FloatArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l. apply_sepcon_adjoint. entailer!.
Qed.
Lemma cvt_neon_strategy7_correctness : cvt_neon_strategy7.
Proof.
  pre_process_default. subst n.
  prop_apply (FloatArray.full_Zlength p 0 l). Intros.
  assert (l = nil) by (destruct l; [reflexivity | simpl in H; rewrite Zlength_cons in H; pose proof (Zlength_nonneg l); lia]).
  subst l. rewrite FloatArray.full_empty. entailer!.
Qed.
Lemma cvt_neon_strategy8_correctness : cvt_neon_strategy8.
Proof.
  pre_process_default. subst n. rewrite FloatArray.undef_full_empty. entailer!.
Qed.
Lemma cvt_neon_strategy21_correctness : cvt_neon_strategy21.
Proof.
  pre_process_default.
  Intros_p H1. subst l2. subst. cancel.
Qed.
Lemma cvt_neon_strategy23_correctness : cvt_neon_strategy23.
Proof.
  pre_process_default.
  Intros_p H1. subst l. rewrite CharArray.full_empty. entailer!.
Qed.
Lemma cvt_neon_strategy24_correctness : cvt_neon_strategy24.
Proof.
  pre_process_default. subst. cancel.
Qed.
Lemma cvt_neon_strategy26_correctness : cvt_neon_strategy26.
Proof.
  pre_process_default. subst n. rewrite CharArray.undef_full_empty. entailer!.
Qed.
Lemma cvt_neon_strategy30_correctness : cvt_neon_strategy30.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength p n l).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. rewrite <- H. apply Zlength_nonneg.
Qed.
Lemma cvt_neon_strategy22_correctness : cvt_neon_strategy22.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (CharArray.full_split_to_full p m n l).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l2. apply_sepcon_adjoint. entailer!.
Qed.
Lemma cvt_neon_strategy25_correctness : cvt_neon_strategy25.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (CharArray.undef_full_split_to_undef_full p m n).
  - dump_pre_spatial. lia.
  - cancel. apply_sepcon_adjoint. entailer!.
Qed.
Lemma cvt_neon_strategy29_correctness : cvt_neon_strategy29.
Proof.
  pre_process_default. subst q.
  replace n2 with (n - n1) by lia.
  sep_apply_l_atomic (CharArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l. apply_sepcon_adjoint. entailer!.
Qed.
Lemma cvt_neon_strategy27_correctness : cvt_neon_strategy27.
Proof.
  pre_process_default. subst n.
  prop_apply (CharArray.full_Zlength p 0 l). Intros.
  assert (l = nil) by (destruct l; [reflexivity | simpl in H; rewrite Zlength_cons in H; pose proof (Zlength_nonneg l); lia]).
  subst l. rewrite CharArray.full_empty. entailer!.
Qed.
Lemma cvt_neon_strategy28_correctness : cvt_neon_strategy28.
Proof.
  pre_process_default. subst n. rewrite CharArray.undef_full_empty. entailer!.
Qed.
Lemma cvt_neon_strategy11_correctness : cvt_neon_strategy11.
Proof.
  pre_process_default. subst.
  sep_apply (FloatArray.full_to_undef_full p n2 l). cancel.
Qed.
Lemma cvt_neon_strategy13_correctness : cvt_neon_strategy13.
Proof.
  pre_process_default. subst.
  sep_apply (IntArray.full_to_undef_full p n2 l). cancel.
Qed.
Lemma cvt_neon_strategy14_correctness : cvt_neon_strategy14.
Proof.
  pre_process_default. subst.
  sep_apply (UIntArray.full_to_undef_full p n2 l). cancel.
Qed.
Lemma cvt_neon_strategy31_correctness : cvt_neon_strategy31.
Proof.
  pre_process_default.
  replace (p + (a + b) * sizeof_front_end_type FET_char) with (p + a * sizeof_front_end_type FET_char + b * sizeof_front_end_type FET_char) by ring.
  entailer!.
Qed.
