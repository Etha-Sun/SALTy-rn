Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From RmaxAvx Require Import rmax_array_strategy_goal.
Import Snaive_C_Rules64.
Require Import RmaxF32.LaneBase RmaxF32.Core.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma rmax_array_strategy1_correctness : rmax_array_strategy1.
Proof.
  pre_process_default.
  Intros_p H1. subst l2. subst. cancel.
Qed.
Lemma rmax_array_strategy3_correctness : rmax_array_strategy3.
Proof.
  pre_process_default.
  Intros_p H1. subst l. rewrite FloatArray.full_empty. entailer!.
Qed.
Lemma rmax_array_strategy4_correctness : rmax_array_strategy4.
Proof.
  pre_process_default. subst. cancel.
Qed.
Lemma rmax_array_strategy6_correctness : rmax_array_strategy6.
Proof.
  pre_process_default. subst n. rewrite FloatArray.undef_full_empty. entailer!.
Qed.
Lemma rmax_array_strategy10_correctness : rmax_array_strategy10.
Proof.
  pre_process_default.
  prop_apply (FloatArray.full_Zlength p n l).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. rewrite <- H. apply Zlength_nonneg.
Qed.
Lemma rmax_array_strategy11_correctness : rmax_array_strategy11.
Proof.
  pre_process_default. subst.
  sep_apply (UIntArray.full_to_undef_full p n2 l). cancel.
Qed.
Lemma rmax_array_strategy12_correctness : rmax_array_strategy12.
Proof.
  pre_process_default. subst q.
  Intros_p H1. subst.
  replace (p + 0 * sizeof_front_end_type FET_float) with p by lia.
  cancel.
Qed.
Lemma rmax_array_strategy2_correctness : rmax_array_strategy2.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (FloatArray.full_split_to_full p m n l).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l2. apply_sepcon_adjoint. entailer!.
Qed.
Lemma rmax_array_strategy5_correctness : rmax_array_strategy5.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (FloatArray.undef_full_split_to_undef_full p m n).
  - dump_pre_spatial. lia.
  - cancel. apply_sepcon_adjoint. entailer!.
Qed.
Lemma rmax_array_strategy9_correctness : rmax_array_strategy9.
Proof.
  pre_process_default. subst q.
  replace n2 with (n - n1) by lia.
  sep_apply_l_atomic (FloatArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l. apply_sepcon_adjoint. entailer!.
Qed.
Lemma rmax_array_strategy7_correctness : rmax_array_strategy7.
Proof.
  pre_process_default. subst n.
  prop_apply (FloatArray.full_Zlength p 0 l). Intros.
  assert (l = nil) by (destruct l; [reflexivity | simpl in H; rewrite Zlength_cons in H; pose proof (Zlength_nonneg l); lia]).
  subst l. rewrite FloatArray.full_empty. entailer!.
Qed.
Lemma rmax_array_strategy8_correctness : rmax_array_strategy8.
Proof.
  pre_process_default. subst n. rewrite FloatArray.undef_full_empty. entailer!.
Qed.
Lemma rmax_array_strategy21_correctness : rmax_array_strategy21.
Proof.
  pre_process_default. subst q.
  prop_apply (FloatArray.full_Zlength p n l). Intros_p Hlen.
  sep_apply_l_atomic (FloatArray.full_split_to_missing_i p i n l fz).
  - dump_pre_spatial. lia.
  - cancel (FloatArray.missing_i p i 0 n l).
    Intros_r v. Intros_r __default_fp32.
    apply_sepcon_adjoint.
    Intros_p Hv. subst v.
    assert (Hi : 0 <= i < Zlength l) by (rewrite Hlen; lia).
    rewrite (Znth_indep l i fz __default_fp32 Hi).
    try unfold StoreFloatAsElement.storeA.
    cancel.
Qed.
Lemma rmax_array_strategy22_correctness : rmax_array_strategy22.
Proof.
  pre_process_default. subst q. subst j.
  prop_apply (FloatArray.missing_i_Zlength p i 0 n l). Intros_p Hlen.
  sep_apply_l_atomic (FloatArray.missing_i_merge_to_full p i n (Znth i l __default_fp32) l).
  - dump_pre_spatial. lia.
  - rewrite replace_Znth_Znth. cancel.
Qed.
