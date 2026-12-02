Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From HvxStrat Require Import hvx_strategy_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Module CheckedHvx : hvx_Strategy_Correct.

Lemma hvx_strategy1_correctness : hvx_strategy1.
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

Lemma hvx_strategy4_correctness : hvx_strategy4.
Proof.
  pre_process_default.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma hvx_strategy5_correctness : hvx_strategy5.
  pre_process_default.
Qed.

Lemma hvx_strategy6_correctness : hvx_strategy6.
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

Lemma hvx_strategy2_correctness : hvx_strategy2.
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

Lemma hvx_strategy3_correctness : hvx_strategy3.
Proof.
  pre_process_default.
  replace (p + i * 1) with (p + i * sizeof (UCHAR))
    by (rewrite sizeof_uchar; lia).
  sep_apply_l_atomic (UCharArray.missing_i_merge_to_full p i n v l).
  - dump_pre_spatial.
    lia.
  - cancel.
Qed.

Lemma hvx_strategy7_correctness : hvx_strategy7.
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

Lemma hvx_strategy8_correctness : hvx_strategy8.
Proof.
  pre_process_default.
  subst l.
  sep_apply_l_atomic (UCharArray.undef_full_to_undef_seg p r).
  cancel.
Qed.

Lemma hvx_strategy9_correctness : hvx_strategy9.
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

Lemma hvx_strategy10_correctness : hvx_strategy10.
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

Lemma hvx_strategy11_correctness : hvx_strategy11.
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

Lemma hvx_strategy12_correctness : hvx_strategy12.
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

Lemma hvx_strategy13_correctness : hvx_strategy13.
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

Lemma hvx_strategy14_correctness : hvx_strategy14.
Proof.
  pre_process_default.
  subst i.
  replace (p + 0 * 1) with p by lia.
  cancel.
  Intros_r w.
  apply_sepcon_adjoint.
  entailer!.
Qed.

Lemma hvx_strategy15_correctness : hvx_strategy15.
Proof.
  pre_process_default.
  subst m.
  cancel.
  Intros_p H.
  Intros_p H2.
  subst l2.
  cancel.
Qed.

Lemma hvx_strategy16_correctness : hvx_strategy16.
Proof.
  pre_process_default.
  subst q m.
  cancel.
Qed.

Lemma hvx_strategy23_correctness : hvx_strategy23.
Proof.
  pre_process_default.
  subst q.
  cancel.
  Intros_p H.
  subst m.
  cancel.
Qed.

Lemma hvx_strategy24_correctness : hvx_strategy24.
Proof.
  pre_process_default.
  subst q.
  remember (n1 + n2) as m eqn:Hm.
  replace n2 with (m - n1) by lia.
  sep_apply_l_atomic (UCharArray.full_merge_to_full p n1 m l1 l2).
  - dump_pre_spatial.
    lia.
  - cancel.
    Intros_r l.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma hvx_strategy17_correctness : hvx_strategy17.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (UCharArray.full_split_to_full p k n l).
  - dump_pre_spatial.
    lia.
  - cancel.
    Intros_r l3.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma hvx_strategy19_correctness : hvx_strategy19.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (UCharArray.undef_full_split_to_undef_full p 1 n).
  - dump_pre_spatial.
    lia.
  - sep_apply_l_atomic (UCharArray.undef_full_to_undef_seg p 1).
    pose proof (UCharArray.undef_seg_unfold p 0 1 ltac:(lia)) as [H _].
    sep_apply H.
    pose proof (UCharArray.undef_seg_empty p 1) as [H2 _].
    sep_apply H2.
    replace (p + 0 * sizeof (UCHAR)) with p by (rewrite sizeof_uchar; lia).
    replace (p + 1 * sizeof (UCHAR)) with (p + 1) by (rewrite sizeof_uchar; lia).
    cancel.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma hvx_strategy20_correctness : hvx_strategy20.
Proof.
  pre_process_default.
  subst q.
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

Lemma hvx_strategy21_correctness : hvx_strategy21.
Proof.
  pre_process_default.
  subst n.
  pose proof (UCharArray.undef_full_empty p) as Hx.
  destruct Hx as [Hx _].
  sep_apply Hx.
  entailer!.
Qed.

Lemma hvx_strategy22_correctness : hvx_strategy22.
Proof.
  pre_process_default.
  sep_apply (UCharArray.full_to_undef_full p n l). cancel.
Qed.


Lemma hvx_strategy25_correctness : hvx_strategy25.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (UCharArray.full_split_to_missing_i p 0 n l 0).
  - dump_pre_spatial.
    lia.
  - replace (p + 0 * sizeof (UCHAR)) with p
      by (rewrite sizeof_uchar; lia).
    cancel (UCharArray.missing_i p 0 0 n l).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p H1.
    subst v.
    cancel.
Qed.

Lemma hvx_strategy26_correctness : hvx_strategy26.
Proof.
  pre_process_default.
  subst q.
  replace p with (p + 0 * sizeof (UCHAR))
    at 2 by (rewrite sizeof_uchar; lia).
  sep_apply_l_atomic (UCharArray.missing_i_merge_to_full p 0 n (Znth 0 l 0) l).
  - dump_pre_spatial.
    lia.
  - rewrite replace_Znth_Znth by lia.
    cancel.
Qed.

Lemma hvx_strategy27_correctness : hvx_strategy27.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (UCharArray.full_split_to_missing_i p i n l 0).
  - dump_pre_spatial.
    lia.
  - split_pure_spatial.
    + cancel (UCharArray.missing_i p i 0 n l).
      Intros_r v.
      apply_sepcon_adjoint.
      Intros_p H5.
      subst v.
      rewrite sizeof_uchar.
      cancel.
    + dump_pre_spatial.
      reflexivity.
Qed.

Lemma hvx_strategy28_correctness : hvx_strategy28.
Proof.
  pre_process_default.
  subst q.
  split_pure_spatial.
  - replace (p + i * 1) with (p + i * sizeof (UCHAR))
      by (rewrite sizeof_uchar; lia).
    sep_apply_l_atomic (UCharArray.missing_i_merge_to_full p i n (Znth i l 0) l).
    + dump_pre_spatial.
      lia.
    + rewrite replace_Znth_Znth by lia.
      cancel.
  - dump_pre_spatial.
    reflexivity.
Qed.

End CheckedHvx.
Include CheckedHvx.
