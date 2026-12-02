Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From VekRvv Require Import rvv_char_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Module CheckedRvvChar : rvv_char_Strategy_Correct.

Lemma rvv_char_strategy1_correctness : rvv_char_strategy1.
Proof.
  pre_process_default.
  sep_apply_l_atomic (CharArray.full_split_to_missing_i p i n l 0).
  - dump_pre_spatial.
    lia.
  - replace (p + i * 1) with (p + i * sizeof (CHAR))
      by (rewrite sizeof_char; lia).
    cancel (CharArray.missing_i p i 0 n l).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p H1.
    subst v.
    cancel.
Qed.

Lemma rvv_char_strategy4_correctness : rvv_char_strategy4.
Proof.
  pre_process_default.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma rvv_char_strategy5_correctness : rvv_char_strategy5.
  pre_process_default.
Qed.

Lemma rvv_char_strategy6_correctness : rvv_char_strategy6.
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

Lemma rvv_char_strategy2_correctness : rvv_char_strategy2.
Proof.
  pre_process_default.
  replace (p + i * 1) with (p + i * sizeof (CHAR))
    by (rewrite sizeof_char; lia).
  sep_apply_l_atomic (CharArray.missing_i_merge_to_full p i n (Znth i l 0) l).
  - dump_pre_spatial.
    lia.
  - rewrite replace_Znth_Znth by lia.
    cancel.
Qed.

Lemma rvv_char_strategy3_correctness : rvv_char_strategy3.
Proof.
  pre_process_default.
  replace (p + i * 1) with (p + i * sizeof (CHAR))
    by (rewrite sizeof_char; lia).
  sep_apply_l_atomic (CharArray.missing_i_merge_to_full p i n v l).
  - dump_pre_spatial.
    lia.
  - cancel.
Qed.

Lemma rvv_char_strategy7_correctness : rvv_char_strategy7.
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

Lemma rvv_char_strategy8_correctness : rvv_char_strategy8.
Proof.
  pre_process_default.
  subst l.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg p r).
  cancel.
Qed.

Lemma rvv_char_strategy9_correctness : rvv_char_strategy9.
Proof.
  pre_process_default.
  sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_missing_i p l i n).
  - dump_pre_spatial.
    lia.
  - replace (p + i * 1) with (p + i * sizeof (CHAR))
      by (rewrite sizeof_char; lia).
    cancel (CharArray.undef_missing_i p i l n).
    apply_sepcon_adjoint.
    cancel (poly_undef_store FET_char (p + i * sizeof (CHAR))).
    cancel.
Qed.

Lemma rvv_char_strategy10_correctness : rvv_char_strategy10.
Proof.
  pre_process_default.
  subst i.
  replace (p + n * 1) with (p + n * sizeof (CHAR))
    by (rewrite sizeof_char; lia).
  sep_apply_l_atomic (CharArray.seg_single p n v).
  sep_apply_l_atomic (CharArray.seg_to_full p n (n + 1) (v :: nil)).
  prop_apply (CharArray.full_Zlength p n l).
  Intros.
  sep_apply_l_atomic (CharArray.full_merge_to_full p n (n + 1) l (v :: nil)).
  - dump_pre_spatial.
    split.
    + rewrite <- H.
      apply Zlength_nonneg.
    + lia.
  - cancel.
Qed.

Lemma rvv_char_strategy11_correctness : rvv_char_strategy11.
Proof.
  pre_process_default.
  subst l.
  sep_apply_l_atomic (CharArray.undef_missing_i_to_undef_seg_head p r n).
  - dump_pre_spatial.
    lia.
  - replace (p + r * 1) with (p + r * sizeof (CHAR))
      by (rewrite sizeof_char; lia).
    cancel.
Qed.

Lemma rvv_char_strategy12_correctness : rvv_char_strategy12.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (CharArray.full_split_to_full p (n - m) n l).
  - dump_pre_spatial.
    lia.
  - replace (n - (n - m)) with m by lia.
    cancel.
    Intros_r l2.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma rvv_char_strategy13_correctness : rvv_char_strategy13.
Proof.
  pre_process_default.
  subst q.
  replace n2 with (n - n1) by lia.
  sep_apply_l_atomic (CharArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial.
    lia.
  - cancel.
    Intros_r l.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma rvv_char_strategy14_correctness : rvv_char_strategy14.
Proof.
  pre_process_default.
  subst i.
  replace (p + 0 * 1) with p by lia.
  cancel.
  Intros_r w.
  apply_sepcon_adjoint.
  entailer!.
Qed.

Lemma rvv_char_strategy15_correctness : rvv_char_strategy15.
Proof.
  pre_process_default.
  sep_apply_l_atomic (CharArray.full_to_undef_full p n l).
  cancel.
Qed.

End CheckedRvvChar.
Include CheckedRvvChar.
Print Assumptions CheckedRvvChar.rvv_char_strategy12_correctness.
