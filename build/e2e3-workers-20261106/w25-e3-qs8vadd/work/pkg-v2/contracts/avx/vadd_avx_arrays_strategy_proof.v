Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From vadd_avx_arrays Require Import vadd_avx_arrays_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma vadd_avx_arrays_strategy1_correctness : vadd_avx_arrays_strategy1.
Proof.
  pre_process_default.
  Intros_p H1. subst l2. subst. cancel.
Qed.
Lemma vadd_avx_arrays_strategy3_correctness : vadd_avx_arrays_strategy3.
Proof.
  pre_process_default.
  Intros_p H1. subst l. rewrite CharArray.full_empty. entailer!.
Qed.
Lemma vadd_avx_arrays_strategy4_correctness : vadd_avx_arrays_strategy4.
Proof.
  pre_process_default. subst. cancel.
Qed.
Lemma vadd_avx_arrays_strategy6_correctness : vadd_avx_arrays_strategy6.
Proof.
  pre_process_default. subst n. rewrite CharArray.undef_full_empty. entailer!.
Qed.
Lemma vadd_avx_arrays_strategy10_correctness : vadd_avx_arrays_strategy10.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength p n l).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. rewrite <- H. apply Zlength_nonneg.
Qed.
Lemma vadd_avx_arrays_strategy2_correctness : vadd_avx_arrays_strategy2.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (CharArray.full_split_to_full p m n l).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l2. apply_sepcon_adjoint. entailer!.
Qed.
Lemma vadd_avx_arrays_strategy5_correctness : vadd_avx_arrays_strategy5.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (CharArray.undef_full_split_to_undef_full p m n).
  - dump_pre_spatial. lia.
  - cancel. apply_sepcon_adjoint. entailer!.
Qed.
Lemma vadd_avx_arrays_strategy9_correctness : vadd_avx_arrays_strategy9.
Proof.
  pre_process_default. subst q.
  replace n2 with (n - n1) by lia.
  sep_apply_l_atomic (CharArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l. apply_sepcon_adjoint. entailer!.
Qed.
Lemma vadd_avx_arrays_strategy7_correctness : vadd_avx_arrays_strategy7.
Proof.
  pre_process_default. subst n.
  prop_apply (CharArray.full_Zlength p 0 l). Intros.
  assert (l = nil) by (destruct l; [reflexivity | simpl in H; rewrite Zlength_cons in H; pose proof (Zlength_nonneg l); lia]).
  subst l. rewrite CharArray.full_empty. entailer!.
Qed.
Lemma vadd_avx_arrays_strategy8_correctness : vadd_avx_arrays_strategy8.
Proof.
  pre_process_default. subst n. rewrite CharArray.undef_full_empty. entailer!.
Qed.
Lemma vadd_avx_arrays_strategy12_correctness : vadd_avx_arrays_strategy12.
Proof.
  pre_process_default.
  rewrite Z.mul_add_distr_r, Z.add_assoc. entailer!.
Qed.
Lemma vadd_avx_arrays_strategy13_correctness : vadd_avx_arrays_strategy13.
Proof.
  pre_process_default.
  rewrite Z.mul_add_distr_r, Z.add_assoc. entailer!.
Qed.
Lemma vadd_avx_arrays_strategy11_correctness : vadd_avx_arrays_strategy11.
Proof.
  pre_process_default. subst.
  sep_apply (UIntArray.full_to_undef_full p n2 l). cancel.
Qed.
