From Coq Require Import ZArith List Lia String Psatz Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic.
From cmp_public Require Import cmp_public_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.
Lemma cmp_public_strategy21_correctness : cmp_public_strategy21.
Proof.
  pre_process_default.
  Intros_p H1. subst l2. subst. cancel.
Qed.
Lemma cmp_public_strategy23_correctness : cmp_public_strategy23.
Proof.
  pre_process_default.
  Intros_p H1. subst l. rewrite CharArray.full_empty. entailer!.
Qed.
Lemma cmp_public_strategy24_correctness : cmp_public_strategy24.
Proof.
  pre_process_default. subst. cancel.
Qed.
Lemma cmp_public_strategy26_correctness : cmp_public_strategy26.
Proof.
  pre_process_default. subst n. rewrite CharArray.undef_full_empty. entailer!.
Qed.
Lemma cmp_public_strategy30_correctness : cmp_public_strategy30.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength p n l).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. rewrite <- H. apply Zlength_nonneg.
Qed.
Lemma cmp_public_strategy22_correctness : cmp_public_strategy22.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (CharArray.full_split_to_full p m n l).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l2. apply_sepcon_adjoint. entailer!.
Qed.
Lemma cmp_public_strategy25_correctness : cmp_public_strategy25.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (CharArray.undef_full_split_to_undef_full p m n).
  - dump_pre_spatial. lia.
  - cancel. apply_sepcon_adjoint. entailer!.
Qed.
Lemma cmp_public_strategy29_correctness : cmp_public_strategy29.
Proof.
  pre_process_default. subst q.
  replace n2 with (n - n1) by lia.
  sep_apply_l_atomic (CharArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l. apply_sepcon_adjoint. entailer!.
Qed.
Lemma cmp_public_strategy27_correctness : cmp_public_strategy27.
Proof.
  pre_process_default. subst n.
  prop_apply (CharArray.full_Zlength p 0 l). Intros.
  assert (l = nil) by (destruct l; [reflexivity | simpl in H; rewrite Zlength_cons in H; pose proof (Zlength_nonneg l); lia]).
  subst l. rewrite CharArray.full_empty. entailer!.
Qed.
Lemma cmp_public_strategy28_correctness : cmp_public_strategy28.
Proof.
  pre_process_default. subst n. rewrite CharArray.undef_full_empty. entailer!.
Qed.

Lemma cmp_public_strategy41_correctness : cmp_public_strategy41.
Proof. pre_process_default. subst. sep_apply (UCharArray.full_to_undef_full p m l). cancel. Qed.

Lemma cmp_public_strategy42_correctness : cmp_public_strategy42.
Proof. pre_process_default. subst. sep_apply (UShortArray.full_to_undef_full p m l). cancel. Qed.

Lemma cmp_public_strategy43_correctness : cmp_public_strategy43.
Proof. pre_process_default. subst. sep_apply (UIntArray.full_to_undef_full p m l). cancel. Qed.

From Qs8Model Require Import MemoryModel BorrowWindow.
Lemma cmp_public_strategy63_correctness : cmp_public_strategy63.
Proof.
 unfold cmp_public_strategy63. intros L n p MM. pre_process_default. subst L.
 sep_apply (rd_mem_restore_z MM p n ltac:(lia) ltac:(assumption)).
 cancel.
Qed.
Lemma cmp_public_strategy62_correctness : cmp_public_strategy62.
Proof. exact cmp_public_strategy63_correctness. Qed.
Lemma cmp_public_strategy61_correctness : cmp_public_strategy61.
Proof.
 unfold cmp_public_strategy61. intros p n MM. pre_process_default.
 sep_apply (rd_mem_borrow_z MM p n ltac:(lia) ltac:(assumption)).
 cancel. Intros_r L. apply_sepcon_adjoint. entailer!; subst; cancel.
Qed.
Print Assumptions cmp_public_strategy61_correctness.
Print Assumptions cmp_public_strategy62_correctness.
Print Assumptions cmp_public_strategy63_correctness.
Lemma cmp_public_strategy64_correctness : cmp_public_strategy64.
Proof.
 unfold cmp_public_strategy64. intros MM. pre_process_default.
 prop_apply (rd_mem_typed MM). Intros.
 split_pure_spatial; [cancel | dump_pre_spatial; assumption].
Qed.
Print Assumptions cmp_public_strategy64_correctness.

Lemma cmp_public_strategy81_correctness : cmp_public_strategy81.
Proof.
 pre_process_default.
 sep_apply(CharArray.full_split_to_missing_i p i n l 0 ltac:(lia)).
 unfold StoreCharAsElement.storeA,StoreCharAsElement.sizeA.
 cancel. Intros_r v. apply_sepcon_adjoint. entailer!. subst v. rewrite sizeof_char. cancel.
Qed.
Lemma cmp_public_strategy82_correctness : cmp_public_strategy82.
Proof.
 pre_process_default.
 pose proof(CharArray.missing_i_merge_to_full p i n (Znth i l 0) l ltac:(lia)) as S.
 rewrite replace_Znth_Znth in S.
 unfold StoreCharAsElement.storeA,StoreCharAsElement.sizeA in S.
 rewrite ?sizeof_char in *. sep_apply S. cancel.
Qed.
Print Assumptions cmp_public_strategy81_correctness.
Print Assumptions cmp_public_strategy82_correctness.
