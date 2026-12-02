Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From VclampAvx Require Import bytes_u8_strategy_goal.
Import Snaive_C_Rules64.
Require Import VclampSpec.VclampSpec.
Require Import VclampAvx.AvxModel.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma bytes_u8_strategy12_correctness : bytes_u8_strategy12.
Proof.
  pre_process_default.
  replace (p + a * sizeof (UCHAR) + b * sizeof (UCHAR)) with (p + (a + b) * sizeof (UCHAR))
    by (rewrite sizeof_uchar; lia).
  cancel.
Qed.

Lemma bytes_u8_strategy13_correctness : bytes_u8_strategy13.
Proof.
  pre_process_default.
  replace (p + a * sizeof (UCHAR) + b * sizeof (UCHAR)) with (p + (a + b) * sizeof (UCHAR))
    by (rewrite sizeof_uchar; lia).
  cancel.
Qed.

Lemma bytes_u8_strategy14_correctness : bytes_u8_strategy14.
Proof.
  pre_process_default.
  replace (p + (a + b) * sizeof (UCHAR)) with (p + a * sizeof (UCHAR) + b * sizeof (UCHAR))
    by (rewrite sizeof_uchar; lia).
  cancel.
Qed.

Lemma bytes_u8_strategy15_correctness : bytes_u8_strategy15.
Proof.
  pre_process_default.
  replace (p + (a + b) * sizeof (UCHAR)) with (p + a * sizeof (UCHAR) + b * sizeof (UCHAR))
    by (rewrite sizeof_uchar; lia).
  cancel.
Qed.

Lemma bytes_u8_strategy1_correctness : bytes_u8_strategy1.
Proof.
  pre_process_default.
  subst q n2.
  Intros_p H.
  subst l2.
  cancel.
Qed.

Lemma bytes_u8_strategy3_correctness : bytes_u8_strategy3.
Proof.
  pre_process_default.
  subst n.
  Intros_p H.
  subst l.
  rewrite UCharArray.full_empty.
  entailer!.
Qed.

Lemma bytes_u8_strategy4_correctness : bytes_u8_strategy4.
Proof.
  pre_process_default.
  subst q n2.
  cancel.
Qed.

Lemma bytes_u8_strategy6_correctness : bytes_u8_strategy6.
Proof.
  pre_process_default.
  subst n.
  rewrite UCharArray.undef_full_empty.
  entailer!.
Qed.

Lemma bytes_u8_strategy10_correctness : bytes_u8_strategy10.
Proof.
  pre_process_default.
  prop_apply (UCharArray.full_Zlength p n l).
  Intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite <- H.
    apply Zlength_nonneg.
Qed.

Lemma bytes_u8_strategy2_correctness : bytes_u8_strategy2.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (UCharArray.full_split_to_full p m n l).
  - dump_pre_spatial.
    lia.
  - cancel.
    Intros_r l2.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma bytes_u8_strategy5_correctness : bytes_u8_strategy5.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (UCharArray.undef_full_split_to_undef_full p m n).
  - dump_pre_spatial.
    lia.
  - cancel.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma bytes_u8_strategy9_correctness : bytes_u8_strategy9.
Proof.
  pre_process_default.
  subst q.
  prop_apply (UCharArray.full_Zlength (p + n1 * sizeof (UCHAR)) n2 l2).
  Intros.
  assert (HM : UCharArray.full p n1 l1 ** UCharArray.full (p + n1 * sizeof (UCHAR)) n2 l2
               |-- UCharArray.full p (n1 + n2) (l1 ++ l2)).
  { pose proof (UCharArray.full_merge_to_full p n1 (n1 + n2) l1 l2) as H1.
    replace (n1 + n2 - n1) with n2 in H1 by lia.
    apply H1.
    pose proof (Zlength_nonneg l2).
    lia. }
  sep_apply HM.
  cancel.
Qed.

Lemma bytes_u8_strategy7_correctness : bytes_u8_strategy7.
Proof.
  pre_process_default.
  subst n.
  prop_apply (UCharArray.full_Zlength p 0 l).
  Intros.
  match goal with Hz : Zlength l = 0 |- _ => rename Hz into HL end.
  destruct l.
  - rewrite UCharArray.full_empty.
    entailer!.
  - rewrite Zlength_cons in HL.
    pose proof (Zlength_nonneg l).
    lia.
Qed.

Lemma bytes_u8_strategy8_correctness : bytes_u8_strategy8.
Proof.
  pre_process_default.
  subst n.
  rewrite UCharArray.undef_full_empty.
  entailer!.
Qed.

Lemma bytes_u8_undef1 : forall p, UCharArray.undef_full p 1 |-- p # UChar |->_.
Proof.
  intros.
  unfold UCharArray.undef_full, store_undef_array.
  simpl.
  replace (p + 0) with p by lia.
  entailer!.
Qed.

Lemma bytes_u8_strategy16_correctness : bytes_u8_strategy16.
Proof.
  pre_process_default.
  subst q n2.
  sep_apply (UIntArray.full_to_undef_full p n1 l).
  cancel.
Qed.

Lemma bytes_u8_strategy17_correctness : bytes_u8_strategy17.
Proof.
  pre_process_default.
  subst q.
  sep_apply_l_atomic (UCharArray.undef_full_split_to_undef_full p 1 n).
  - dump_pre_spatial. lia.
  - replace (p + 1 * sizeof (UCHAR)) with (p + 1) by (rewrite sizeof_uchar; lia).
    sep_apply (bytes_u8_undef1 p).
    cancel.
    apply_sepcon_adjoint.
    entailer!.
Qed.

Lemma bytes_u8_strategy18_correctness : bytes_u8_strategy18.
Proof.
  pre_process_default.
  unfold UCharArray.full, store_array.
  simpl.
  replace (p + 0) with p by lia.
  entailer!.
Qed.
