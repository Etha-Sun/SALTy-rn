Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From vcvt_neon_arrays Require Import vcvt_neon_arrays_strategy_goal.
Import Snaive_C_Rules64.
Require Import VcvtLanes.NeonLanes.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma vcvt_neon_arrays_strategy1_correctness : vcvt_neon_arrays_strategy1.
Proof.
  pre_process_default.
  Intros_p H1. subst l2. subst. cancel.
Qed.
Lemma vcvt_neon_arrays_strategy3_correctness : vcvt_neon_arrays_strategy3.
Proof.
  pre_process_default.
  Intros_p H1. subst l. rewrite FloatArray.full_empty. entailer!.
Qed.
Lemma vcvt_neon_arrays_strategy4_correctness : vcvt_neon_arrays_strategy4.
Proof.
  pre_process_default. subst. cancel.
Qed.
Lemma vcvt_neon_arrays_strategy6_correctness : vcvt_neon_arrays_strategy6.
Proof.
  pre_process_default. subst n. rewrite FloatArray.undef_full_empty. entailer!.
Qed.
Lemma vcvt_neon_arrays_strategy10_correctness : vcvt_neon_arrays_strategy10.
Proof.
  pre_process_default.
  prop_apply (FloatArray.full_Zlength p n l).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. rewrite <- H. apply Zlength_nonneg.
Qed.
Lemma vcvt_neon_arrays_strategy11_correctness : vcvt_neon_arrays_strategy11.
Proof.
  pre_process_default. subst.
  sep_apply (UIntArray.full_to_undef_full p n2 l). cancel.
Qed.
Lemma vcvt_neon_arrays_strategy2_correctness : vcvt_neon_arrays_strategy2.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (FloatArray.full_split_to_full p m n l).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l2. apply_sepcon_adjoint. entailer!.
Qed.
Lemma vcvt_neon_arrays_strategy5_correctness : vcvt_neon_arrays_strategy5.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (FloatArray.undef_full_split_to_undef_full p m n).
  - dump_pre_spatial. lia.
  - cancel. apply_sepcon_adjoint. entailer!.
Qed.
Lemma vcvt_neon_arrays_strategy9_correctness : vcvt_neon_arrays_strategy9.
Proof.
  pre_process_default. subst q.
  replace n2 with (n - n1) by lia.
  sep_apply_l_atomic (FloatArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l. apply_sepcon_adjoint. entailer!.
Qed.
Lemma vcvt_neon_arrays_strategy7_correctness : vcvt_neon_arrays_strategy7.
Proof.
  pre_process_default. subst n.
  prop_apply (FloatArray.full_Zlength p 0 l). Intros.
  assert (l = nil) by (destruct l; [reflexivity | simpl in H; rewrite Zlength_cons in H; pose proof (Zlength_nonneg l); lia]).
  subst l. rewrite FloatArray.full_empty. entailer!.
Qed.
Lemma vcvt_neon_arrays_strategy8_correctness : vcvt_neon_arrays_strategy8.
Proof.
  pre_process_default. subst n. rewrite FloatArray.undef_full_empty. entailer!.
Qed.
Lemma vcvt_neon_arrays_strategy12_correctness : vcvt_neon_arrays_strategy12.
Proof.
  pre_process_default.
  rewrite Z.mul_add_distr_r, Z.add_assoc. entailer!.
Qed.
Lemma vcvt_neon_arrays_strategy13_correctness : vcvt_neon_arrays_strategy13.
Proof.
  pre_process_default.
  rewrite Z.mul_add_distr_r, Z.add_assoc. entailer!.
Qed.
