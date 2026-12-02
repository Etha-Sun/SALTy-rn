Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From VekRvv Require Import rvv_uchar_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Module CheckedRvvUChar : rvv_uchar_Strategy_Correct.

Lemma rvv_uchar_strategy1_correctness : rvv_uchar_strategy1.
Proof.
  pre_process_default.
  sep_apply_l_atomic (UCharArray.full_split_to_missing_i p i n l 0).
  - dump_pre_spatial.
    lia.
  - replace (p + i * 1) with (p + i * sizeof (UCHAR))
      by (rewrite sizeof_uchar; lia).
    cancel (UCharArray.missing_i p i 0 n l).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p H1.
    subst v.
    cancel.
Qed.

Lemma rvv_uchar_strategy4_correctness : rvv_uchar_strategy4.
Proof.
  pre_process_default.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma rvv_uchar_strategy5_correctness : rvv_uchar_strategy5.
  pre_process_default.
Qed.

Lemma rvv_uchar_strategy6_correctness : rvv_uchar_strategy6.
Proof.
  pre_process_default.
  prop_apply (UCharArray.full_Zlength p n l1).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite <- H.
    apply Zlength_nonneg.
Qed.

Lemma rvv_uchar_strategy2_correctness : rvv_uchar_strategy2.
Proof.
  pre_process_default.
  replace (p + i * 1) with (p + i * sizeof (UCHAR))
    by (rewrite sizeof_uchar; lia).
  sep_apply_l_atomic (UCharArray.missing_i_merge_to_full p i n (Znth i l 0) l).
  - dump_pre_spatial.
    lia.
  - rewrite replace_Znth_Znth by lia.
    cancel.
Qed.

Lemma rvv_uchar_strategy3_correctness : rvv_uchar_strategy3.
Proof.
  pre_process_default.
  replace (p + i * 1) with (p + i * sizeof (UCHAR))
    by (rewrite sizeof_uchar; lia).
  sep_apply_l_atomic (UCharArray.missing_i_merge_to_full p i n v l).
  - dump_pre_spatial.
    lia.
  - cancel.
Qed.

Lemma rvv_uchar_strategy7_correctness : rvv_uchar_strategy7.
Proof.
  pre_process_default.
  subst n.
  Intros_p H.
  subst l.
  rewrite UCharArray.full_empty.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    reflexivity.
Qed.

Lemma rvv_uchar_strategy8_correctness : rvv_uchar_strategy8.
Proof.
  pre_process_default.
  subst l.
  sep_apply_l_atomic (UCharArray.undef_full_to_undef_seg p r).
  cancel.
Qed.

Lemma rvv_uchar_strategy9_correctness : rvv_uchar_strategy9.
Proof.
  pre_process_default.
  sep_apply_l_atomic (UCharArray.undef_seg_split_to_undef_missing_i p l i n).
  - dump_pre_spatial.
    lia.
  - replace (p + i * 1) with (p + i * sizeof (UCHAR))
      by (rewrite sizeof_uchar; lia).
    cancel (UCharArray.undef_missing_i p i l n).
    apply_sepcon_adjoint.
    cancel (poly_undef_store FET_char (p + i * sizeof (UCHAR))).
    cancel.
Qed.

Lemma rvv_uchar_strategy10_correctness : rvv_uchar_strategy10.
Proof.
  pre_process_default.
  subst i.
  replace (p + n * 1) with (p + n * sizeof (UCHAR))
    by (rewrite sizeof_uchar; lia).
  sep_apply_l_atomic (UCharArray.seg_single p n v).
  sep_apply_l_atomic (UCharArray.seg_to_full p n (n + 1) (v :: nil)).
  prop_apply (UCharArray.full_Zlength p n l).
  Intros.
  sep_apply_l_atomic (UCharArray.full_merge_to_full p n (n + 1) l (v :: nil)).
  - dump_pre_spatial.
    split.
    + rewrite <- H.
      apply Zlength_nonneg.
    + lia.
  - cancel.
Qed.

Lemma rvv_uchar_strategy11_correctness : rvv_uchar_strategy11.
Proof.
  pre_process_default.
  subst l.
  sep_apply_l_atomic (UCharArray.undef_missing_i_to_undef_seg_head p r n).
  - dump_pre_spatial.
    lia.
  - replace (p + r * 1) with (p + r * sizeof (UCHAR))
      by (rewrite sizeof_uchar; lia).
    cancel.
Qed.

Lemma rvv_uchar_strategy12_correctness : rvv_uchar_strategy12.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (UCharArray.full_split_to_full p (n - m) n l).
  - dump_pre_spatial.
    lia.
  - replace (n - (n - m)) with m by lia.
    cancel.
    Intros_r l2.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma rvv_uchar_strategy13_correctness : rvv_uchar_strategy13.
Proof.
  pre_process_default.
  subst q.
  replace n2 with (n - n1) by lia.
  sep_apply_l_atomic (UCharArray.full_merge_to_full p n1 n l1 l2).
  - dump_pre_spatial.
    lia.
  - cancel.
    Intros_r l.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma rvv_uchar_strategy14_correctness : rvv_uchar_strategy14.
Proof.
  pre_process_default.
  subst i.
  replace (p + 0 * 1) with p by lia.
  cancel.
  Intros_r w.
  apply_sepcon_adjoint.
  entailer!.
Qed.

Lemma rvv_uchar_strategy15_correctness : rvv_uchar_strategy15.
Proof.
  pre_process_default.
  sep_apply_l_atomic (UCharArray.full_to_undef_full p n l).
  cancel.
Qed.

End CheckedRvvUChar.
Include CheckedRvvUChar.
Print Assumptions CheckedRvvUChar.rvv_uchar_strategy12_correctness.
