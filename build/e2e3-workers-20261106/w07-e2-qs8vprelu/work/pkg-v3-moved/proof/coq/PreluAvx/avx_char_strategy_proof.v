Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From PreluAvx Require Import avx_char_strategy_goal.
Import Snaive_C_Rules64.
Require Import PreluSpec.AvxChar.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Module CheckedAvxChar : avx_char_Strategy_Correct.

Lemma avx_char_strategy4_correctness : avx_char_strategy4.
Proof.
  pre_process_default.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma avx_char_strategy6_correctness : avx_char_strategy6.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength p n l1).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite <- H.
    apply Zlength_nonneg.
Qed.

Lemma avx_char_strategy7_correctness : avx_char_strategy7.
Proof.
  pre_process_default.
  subst n.
  Intros_p H.
  subst l.
  rewrite CharArray.full_empty.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    reflexivity.
Qed.

Lemma avx_char_strategy14_correctness : avx_char_strategy14.
Proof.
  pre_process_default.
  subst n2.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma avx_char_strategy18_correctness : avx_char_strategy18.
Proof.
  pre_process_default.
  prop_apply (char_full_range p n l).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assumption.
Qed.

Lemma avx_char_strategy13_correctness : avx_char_strategy13.
Proof.
  pre_process_default.
  subst q.
  pose proof (CharArray.full_merge_to_full p n1 (n1 + n2) l1 l2) as Hm.
  replace (n1 + n2 - n1) with n2 in Hm by lia.
  sep_apply_l_atomic Hm.
  - dump_pre_spatial.
    lia.
  - cancel.
    Intros_r l.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma avx_char_strategy15_correctness : avx_char_strategy15.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength p n l).
  Intros.
  sep_apply_l_atomic (CharArray.full_split_to_full p (q - p) n l).
  - dump_pre_spatial.
    lia.
  - sep_apply_l_atomic (CharArray.full_split_to_full (p + (q - p) * sizeof(CHAR)) m (n - (q - p)) (sublist (q - p) n l)).
    + dump_pre_spatial.
      lia.
    + rewrite sublist_sublist_gen by lia.
      rewrite sublist_sublist_gen by lia.
      replace (q - p + 0) with (q - p) by lia.
      replace (q - p + (n - (q - p))) with n by lia.
      rewrite !sizeof_char, !Z.mul_1_r.
      replace (p + (q - p)) with q by lia.
      replace (n - (q - p) - m) with (p + n - (q + m)) by lia.
      cancel.
      Intros_r l2.
      apply_sepcon_adjoint.
      entailer!.
Qed.

Lemma avx_char_strategy19_correctness : avx_char_strategy19.
Proof.
  pre_process_default.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply Z.rem_1_r.
Qed.

Lemma avx_char_strategy20_correctness : avx_char_strategy20.
Proof.
  pre_process_default. subst.
  sep_apply (UIntArray.full_to_undef_full p n2 l). cancel.
Qed.

Lemma char_full_single_to_store : forall p a,
  CharArray.full p 1 (a :: nil) |-- p # Char |-> a.
Proof.
  intros.
  rewrite CharArray.full_unfold.
  replace (p + 0 * sizeof ( CHAR )) with p by lia.
  cancel (p # Char |-> a).
  rewrite CharArray.seg_empty; Intros; normalize ; cancel.
Qed.

Lemma char_store_to_full_single : forall p a,
  p # Char |-> a |-- CharArray.full p 1 (a :: nil).
Proof.
  intros.
  rewrite CharArray.full_unfold.
  replace (p + 0 * sizeof ( CHAR )) with p by lia.
  rewrite CharArray.seg_empty.
  cancel (p # Char |-> a).
  entailer!.
Qed.

Lemma avx_char_strategy21_correctness : avx_char_strategy21.
Proof.
  pre_process_default.
  prop_apply (CharArray.full_Zlength p n l).
  Intros.
  sep_apply_l_atomic (CharArray.full_split_to_full p (q - p) n l).
  - dump_pre_spatial.
    lia.
  - sep_apply_l_atomic (CharArray.full_split_to_full (p + (q - p) * sizeof(CHAR)) 1 (n - (q - p)) (sublist (q - p) n l)).
    + dump_pre_spatial.
      lia.
    + rewrite !sublist_sublist_gen by lia.
      replace (q - p + 0) with (q - p) by lia.
      replace (q - p + 1) with ((q - p) + 1) by lia.
      replace (q - p + (n - (q - p))) with n by lia.
      rewrite (sublist_single 0 (q - p) l) by lia.
      sep_apply char_full_single_to_store.
      rewrite !sizeof_char, !Z.mul_1_r.
      replace (p + (q - p)) with q by lia.
      replace (p + (q - p) + 1) with (q + 1) by lia.
      replace (n - (q - p) - 1) with (p + n - (q + 1)) by lia.
      cancel.
      Intros_r v.
      apply_sepcon_adjoint.
      entailer!.
Qed.

Lemma avx_char_strategy22_correctness : avx_char_strategy22.
Proof.
  pre_process_default.
  subst q r.
  prop_apply (CharArray.full_Zlength p n1 l1).
  prop_apply (CharArray.full_Zlength (p + n1 + 1) n2 l2).
  Intros. pose proof (Zlength_nonneg l1). pose proof (Zlength_nonneg l2).
  sep_apply char_store_to_full_single.
  pose proof (CharArray.full_merge_to_full p n1 (n1 + 1) l1 (v :: nil)) as Hm1.
  pose proof (CharArray.full_merge_to_full p (n1 + 1) (n1 + 1 + n2) (l1 ++ v :: nil) l2) as Hm2.
  replace (n1 + 1 - n1) with 1 in Hm1 by lia.
  rewrite !sizeof_char, !Z.mul_1_r in Hm1, Hm2.
  replace (n1 + 1 + n2 - (n1 + 1)) with n2 in Hm2 by lia.
  replace (p + (n1 + 1)) with (p + n1 + 1) in Hm2 by lia.
  sep_apply_l_atomic Hm1.
  - dump_pre_spatial.
    lia.
  - sep_apply_l_atomic Hm2.
    + dump_pre_spatial.
      lia.
    + rewrite <- app_assoc.
      simpl.
      cancel.
      Intros_r l.
      Intros_r n.
      apply_sepcon_adjoint.
      entailer!.
Qed.

End CheckedAvxChar.
Include CheckedAvxChar.
