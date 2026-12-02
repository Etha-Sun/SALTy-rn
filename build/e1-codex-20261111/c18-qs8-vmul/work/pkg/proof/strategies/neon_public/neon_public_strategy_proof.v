From Coq Require Import ZArith List Lia String Psatz Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic.
From neon_public Require Import neon_public_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.
Lemma neon_public_strategy21_correctness : neon_public_strategy21.
Proof.
  pre_process_default.
  Intros_p H1. subst l2. subst. cancel.
Qed.
Lemma neon_public_strategy23_correctness : neon_public_strategy23.
Proof.
  pre_process_default.
  Intros_p H1. subst l. rewrite CharArray.full_empty. entailer!.
Qed.
Lemma neon_public_strategy24_correctness : neon_public_strategy24.
Proof.
  pre_process_default. subst. cancel.
Qed.
Lemma neon_public_strategy26_correctness : neon_public_strategy26.
Proof.
  pre_process_default. subst n. rewrite CharArray.undef_full_empty. entailer!.
Qed.
Lemma neon_public_strategy30_correctness : neon_public_strategy30.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength p n l).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. rewrite <- H. apply Zlength_nonneg.
Qed.
Lemma neon_public_strategy22_correctness : neon_public_strategy22.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (CharArray.full_split_to_full p m n l).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l2. apply_sepcon_adjoint. entailer!.
Qed.
Lemma neon_public_strategy25_correctness : neon_public_strategy25.
Proof.
  pre_process_default. subst q.
  sep_apply_l_atomic (CharArray.undef_full_split_to_undef_full p m n).
  - dump_pre_spatial. lia.
  - cancel. apply_sepcon_adjoint. entailer!.
Qed.
Lemma neon_public_strategy29_correctness : neon_public_strategy29.
Proof.
  pre_process_default. subst q.
  replace n2 with (n - n1) by lia.
  sep_apply_l_atomic (CharArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial. lia.
  - cancel. Intros_r l. apply_sepcon_adjoint. entailer!.
Qed.
Lemma neon_public_strategy27_correctness : neon_public_strategy27.
Proof.
  pre_process_default. subst n.
  prop_apply (CharArray.full_Zlength p 0 l). Intros.
  assert (l = nil) by (destruct l; [reflexivity | simpl in H; rewrite Zlength_cons in H; pose proof (Zlength_nonneg l); lia]).
  subst l. rewrite CharArray.full_empty. entailer!.
Qed.
Lemma neon_public_strategy28_correctness : neon_public_strategy28.
Proof.
  pre_process_default. subst n. rewrite CharArray.undef_full_empty. entailer!.
Qed.

Lemma neon_public_strategy41_correctness : neon_public_strategy41.
Proof. pre_process_default. subst. sep_apply (UCharArray.full_to_undef_full p m l). cancel. Qed.

Lemma neon_public_strategy42_correctness : neon_public_strategy42.
Proof. pre_process_default. subst. sep_apply (UShortArray.full_to_undef_full p m l). cancel. Qed.

Lemma neon_public_strategy43_correctness : neon_public_strategy43.
Proof. pre_process_default. subst. sep_apply (UIntArray.full_to_undef_full p m l). cancel. Qed.

From Qs8Model Require Import MemoryModel BorrowWindow.
Lemma neon_public_strategy63_correctness : neon_public_strategy63.
Proof.
 unfold neon_public_strategy63. intros L n p MM. pre_process_default. subst L.
 sep_apply (rd_mem_restore_z MM p n ltac:(lia) ltac:(assumption)).
 cancel.
Qed.
Lemma neon_public_strategy62_correctness : neon_public_strategy62.
Proof. exact neon_public_strategy63_correctness. Qed.
Lemma neon_public_strategy61_correctness : neon_public_strategy61.
Proof.
 unfold neon_public_strategy61. intros p n MM. pre_process_default.
 sep_apply (rd_mem_borrow_z MM p n ltac:(lia) ltac:(assumption)).
 cancel. Intros_r L. apply_sepcon_adjoint. entailer!; subst; cancel.
Qed.
Print Assumptions neon_public_strategy61_correctness.
Print Assumptions neon_public_strategy62_correctness.
Print Assumptions neon_public_strategy63_correctness.
Lemma neon_public_strategy64_correctness : neon_public_strategy64.
Proof.
 unfold neon_public_strategy64. intros MM. pre_process_default.
 prop_apply (rd_mem_typed MM). Intros.
 split_pure_spatial; [cancel | dump_pre_spatial; assumption].
Qed.
Print Assumptions neon_public_strategy64_correctness.

From Qs8Model Require Import ByteViews.
Lemma neon_public_strategy71_correctness : neon_public_strategy71.
Proof. pre_process_default. subst q. Intros_p Hlen. subst m. rewrite byte_undef_view. cancel. Qed.
Lemma neon_public_strategy72_correctness : neon_public_strategy72.
Proof. pre_process_default. subst q. Intros_p Hlen. subst m. change (CharArray.undef_full p n) with (UCharArray.undef_full p n). cancel. Qed.
Lemma neon_public_strategy73_correctness : neon_public_strategy73.
Proof. pre_process_default. sep_apply (unsigned_signed_array l p n). cancel. Intros_r r m. apply_sepcon_adjoint. entailer!. Qed.
Lemma neon_public_strategy74_correctness : neon_public_strategy74.
Proof. pre_process_default. sep_apply (unsigned_signed_array r q m). cancel. Intros_r s u. apply_sepcon_adjoint. entailer!. Qed.
Print Assumptions neon_public_strategy71_correctness.
Print Assumptions neon_public_strategy72_correctness.
Print Assumptions neon_public_strategy73_correctness.
Print Assumptions neon_public_strategy74_correctness.

Lemma neon_public_strategy75_correctness : neon_public_strategy75.
Proof. pre_process_default. subst q. Intros_p Hlen. subst m. cancel. Qed.
Print Assumptions neon_public_strategy75_correctness.
