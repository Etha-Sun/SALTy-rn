Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
From X86Lib Require Import X86Base.
From MpStrat Require Import mp_arrays_strategy_goal.
From SimpleC.SL Require Import SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma undef_full_one_c : forall x, CharArray.undef_full x 1 |-- poly_undef_store FET_char x.
Proof.
  intros. unfold CharArray.undef_full, store_undef_array. simpl.
  replace (x + 0) with x by lia. entailer!.
Qed.

Lemma undef_full_one_uc : forall x, UCharArray.undef_full x 1 |-- poly_undef_store FET_uchar x.
Proof.
  intros. unfold UCharArray.undef_full, store_undef_array. simpl.
  replace (x + 0) with x by lia. entailer!.
Qed.

Module CheckedMpArrays : mp_arrays_Strategy_Correct.

Lemma mp_arrays_strategy1_correctness : mp_arrays_strategy1.
Proof.
  pre_process_default.
  sep_apply (CharArray.full_to_undef_full p n l). cancel.
Qed.

Lemma mp_arrays_strategy2_correctness : mp_arrays_strategy2.
Proof.
  pre_process_default.
  sep_apply (UCharArray.full_to_undef_full p n l). cancel.
Qed.

Lemma mp_arrays_strategy3_correctness : mp_arrays_strategy3.
Proof.
  pre_process_default.
  sep_apply (CharArray.full_to_mixed_full p n l). unfold some_all. cancel.
Qed.

Lemma mp_arrays_strategy4_correctness : mp_arrays_strategy4.
Proof.
  pre_process_default.
  unfold some_all. sep_apply (CharArray.mixed_full_to_full p n l). cancel.
Qed.

Lemma mp_arrays_strategy5_correctness : mp_arrays_strategy5.
Proof.
  pre_process_default.
  sep_apply (CharArray.mixed_full_to_undef_full p n S). cancel.
Qed.

Lemma mp_arrays_strategy6_correctness : mp_arrays_strategy6.
Proof.
  pre_process_default.
  sep_apply (UCharArray.full_to_mixed_full p n l). unfold some_all. cancel.
Qed.

Lemma mp_arrays_strategy7_correctness : mp_arrays_strategy7.
Proof.
  pre_process_default.
  unfold some_all. sep_apply (UCharArray.mixed_full_to_full p n l). cancel.
Qed.

Lemma mp_arrays_strategy8_correctness : mp_arrays_strategy8.
Proof.
  pre_process_default.
  sep_apply (UCharArray.mixed_full_to_undef_full p n S). cancel.
Qed.

Lemma mp_arrays_strategy9_correctness : mp_arrays_strategy9.
Proof.
  pre_process_default.
  sep_apply (UIntArray.full_to_undef_full p n l). cancel.
Qed.

Lemma mp_arrays_strategy10_correctness : mp_arrays_strategy10.
Proof.
  pre_process_default. subst.
  sep_apply (CharArray.undef_full_split_to_undef_full p 1 n); [ | lia ].
  sep_apply (undef_full_one_c p).
  replace (p + 1 * sizeof_front_end_type FET_char) with (p + 1) by (unfold sizeof_front_end_type; simpl; lia).
  cancel. apply_sepcon_adjoint. entailer!.
Qed.

Lemma mp_arrays_strategy11_correctness : mp_arrays_strategy11.
Proof.
  pre_process_default. subst.
  sep_apply (UCharArray.undef_full_split_to_undef_full p 1 n); [ | lia ].
  sep_apply (undef_full_one_uc p).
  replace (p + 1 * sizeof_front_end_type FET_uchar) with (p + 1) by (unfold sizeof_front_end_type; simpl; lia).
  cancel. apply_sepcon_adjoint. entailer!.
Qed.

Lemma mp_arrays_strategy12_correctness : mp_arrays_strategy12.
Proof.
  pre_process_default. subst.
  sep_apply (CharArray.full_to_undef_full p n2 l). cancel.
Qed.

Lemma mp_arrays_strategy13_correctness : mp_arrays_strategy13.
Proof.
  pre_process_default. subst.
  sep_apply (UCharArray.full_to_undef_full p n2 l). cancel.
Qed.

End CheckedMpArrays.
Include CheckedMpArrays.
Print Assumptions CheckedMpArrays.mp_arrays_strategy3_correctness.
Print Assumptions CheckedMpArrays.mp_arrays_strategy5_correctness.
