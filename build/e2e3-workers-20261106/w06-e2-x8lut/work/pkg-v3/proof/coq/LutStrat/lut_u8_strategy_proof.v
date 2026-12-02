Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From LutStrat Require Import lut_u8_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Module CheckedLutU8 : lut_u8_Strategy_Correct.

Lemma lut_u8_strategy1_correctness : lut_u8_strategy1.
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

Lemma lut_u8_strategy4_correctness : lut_u8_strategy4.
Proof.
  pre_process_default.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma lut_u8_strategy5_correctness : lut_u8_strategy5.
  pre_process_default.
Qed.

Lemma lut_u8_strategy6_correctness : lut_u8_strategy6.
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

Lemma lut_u8_strategy2_correctness : lut_u8_strategy2.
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

Lemma lut_u8_strategy3_correctness : lut_u8_strategy3.
Proof.
  pre_process_default.
  replace (p + i * 1) with (p + i * sizeof (UCHAR))
    by (rewrite sizeof_uchar; lia).
  sep_apply_l_atomic (UCharArray.missing_i_merge_to_full p i n v l).
  - dump_pre_spatial.
    lia.
  - cancel.
Qed.

Lemma lut_u8_strategy7_correctness : lut_u8_strategy7.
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

Lemma lut_u8_strategy8_correctness : lut_u8_strategy8.
Proof.
  pre_process_default.
  subst l.
  sep_apply_l_atomic (UCharArray.undef_full_to_undef_seg p r).
  cancel.
Qed.

Lemma lut_u8_strategy9_correctness : lut_u8_strategy9.
Proof.
  pre_process_default.
  sep_apply_l_atomic (UCharArray.undef_seg_split_to_undef_missing_i p l i n).
  - dump_pre_spatial.
    lia.
  - replace (p + i * 1) with (p + i * sizeof (UCHAR))
      by (rewrite sizeof_uchar; lia).
    cancel (UCharArray.undef_missing_i p i l n).
    apply_sepcon_adjoint.
    cancel (poly_undef_store FET_uchar (p + i * sizeof (UCHAR))).
    cancel.
Qed.

Lemma lut_u8_strategy10_correctness : lut_u8_strategy10.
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

Lemma lut_u8_strategy11_correctness : lut_u8_strategy11.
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

Lemma lut_u8_strategy12_correctness : lut_u8_strategy12.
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

Lemma lut_u8_strategy13_correctness : lut_u8_strategy13.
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

Lemma lut_u8_strategy14_correctness : lut_u8_strategy14.
Proof.
  pre_process_default.
  subst i.
  replace (p + 0 * 1) with p by lia.
  cancel.
  Intros_r w.
  apply_sepcon_adjoint.
  entailer!.
Qed.

Lemma lut_u8_strategy15_correctness : lut_u8_strategy15.
Proof.
  pre_process_default.
  subst m.
  cancel.
  Intros_p H.
  Intros_p H2.
  subst l2.
  cancel.
Qed.

Lemma lut_u8_strategy16_correctness : lut_u8_strategy16.
Proof.
  pre_process_default.
  subst q m.
  cancel.
Qed.

Lemma lut_u8_strategy17_correctness : lut_u8_strategy17.
Proof.
  pre_process_default.
  sep_apply_l_atomic (UCharArray.full_split_to_full p k n l).
  - dump_pre_spatial.
    lia.
  - cancel.
    Intros_r l3.
    apply_sepcon_adjoint.
    entailer!.
Qed.

End CheckedLutU8.
Include CheckedLutU8.
