(* The QCP front end prints the C float literals as fp32_of_real(<exact decimal>).  The literals of the kernels
   are exactly representable binary32 numbers, so fp32_of_real returns the bit pattern c_* of SigmoidLanes.v. *)
From Coq Require Import ZArith Reals Psatz.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From SigLanes Require Import LaneBase SigmoidLanes.

Lemma fp32_of_real_correct : forall r,
  in_float32_range mode_NE r ->
  Binary.B2R 24 128 (fp32_of_real r) = rounded32 mode_NE r /\
  Binary.is_finite 24 128 (fp32_of_real r) = true.
Proof.
  intros r Hr. unfold in_float32_range in Hr.
  unfold fp32_of_real. cbv zeta.
  set (rr := rounded32 mode_NE r) in *.
  set (sz := Rlt_bool r 0).
  assert (Hg : generic_format radix2 fexp32 rr) by apply rounded32_generic.
  pose proof (binary_normalize_correct 24 128
                (eq_refl : Prec_gt_0 24) (eq_refl : Prec_lt_emax 24 128)
                mode_NE
                (Ztrunc (scaled_mantissa radix2 fexp32 rr))
                (cexp radix2 fexp32 rr) sz) as HC.
  change (SpecFloat.fexp 24 128) with fexp32 in HC.
  rewrite <- Hg in HC. cbv zeta in HC.
  rewrite (round_generic radix2 fexp32 (round_mode mode_NE) rr Hg) in HC.
  rewrite Rlt_bool_true in HC by exact Hr.
  destruct HC as [HR [Hfin _]]. split; assumption.
Qed.

Local Open Scope R_scope.
Lemma fin_strict : forall x : fp32, Binary.is_finite 24 128 x = true -> Binary.B2R 24 128 x <> 0 -> Binary.is_finite_strict 24 128 x = true.
Proof.
  intros x H1 H2. destruct x; simpl in *; try reflexivity; exfalso; apply H2; reflexivity.
Qed.

Lemma fp32_real_bits : forall r n,
  Binary.is_finite 24 128 (fp32_of_bits n) = true ->
  r <> 0 ->
  r = Binary.B2R 24 128 (fp32_of_bits n) ->
  fp32_of_real r = fp32_of_bits n.
Proof.
  intros r n Hf Hnz HB.
  assert (Hg : generic_format radix2 fexp32 r).
  { rewrite HB. apply generic_format_B2R. }
  assert (Hr : in_float32_range mode_NE r).
  { unfold in_float32_range, rounded32.
    replace (round radix2 fexp32 (round_mode mode_NE) r) with r by (symmetry; apply round_generic; [apply valid_rnd_N|exact Hg]).
    rewrite HB. apply abs_B2R_lt_emax. }
  assert (Hrr : rounded32 mode_NE r = r) by (unfold rounded32; apply round_generic; [apply valid_rnd_N|exact Hg]).
  pose proof (fp32_of_real_correct r Hr) as [H1 H2].
  rewrite Hrr in H1.
  apply Binary.B2R_inj; [apply fin_strict; [exact H2|rewrite H1; exact Hnz]|apply fin_strict; [exact Hf|rewrite <- HB; exact Hnz]|].
  rewrite H1. exact HB.
Qed.

Lemma fp32_bits_ext : forall x n, bits_of_fp32 x = n -> x = fp32_of_bits n.
Proof.
  intros x n H. subst n. unfold fp32_of_bits, bits_of_fp32, b32_of_bits, bits_of_b32.
  symmetry. exact (binary_float_of_bits_of_binary_float 23 8 _ _ _ x).
Qed.

Ltac real_const c :=
  unfold c; apply fp32_real_bits; [reflexivity | lra | cbv; unfold Rdiv; lra].

Lemma real_one : fp32_of_real 1.0 = c_one.
Proof. unfold c_one, of32. apply fp32_real_bits; [reflexivity | lra | cbv; unfold Rdiv; lra]. Qed.
Lemma real_magic : fp32_of_real 12583039.0 = c_magic.
Proof. unfold c_magic, of32. apply fp32_real_bits; [reflexivity | lra | cbv; unfold Rdiv; lra]. Qed.
Lemma real_log2e : fp32_of_real 1.44269502162933349609375 = c_log2e.
Proof. unfold c_log2e, of32. apply fp32_real_bits; [reflexivity | lra | cbv; unfold Rdiv; lra]. Qed.
Lemma real_c5 : fp32_of_real 0.00828929059207439422607421875 = c_c5.
Proof. unfold c_c5, of32. apply fp32_real_bits; [reflexivity | lra | cbv; unfold Rdiv; lra]. Qed.
Lemma real_c4 : fp32_of_real 0.0418978221714496612548828125 = c_c4.
Proof. unfold c_c4, of32. apply fp32_real_bits; [reflexivity | lra | cbv; unfold Rdiv; lra]. Qed.
Lemma real_c3 : fp32_of_real 0.16667652130126953125 = c_c3.
Proof. unfold c_c3, of32. apply fp32_real_bits; [reflexivity | lra | cbv; unfold Rdiv; lra]. Qed.
Lemma real_c2 : fp32_of_real 0.4999915063381195068359375 = c_c2.
Proof. unfold c_c2, of32. apply fp32_real_bits; [reflexivity | lra | cbv; unfold Rdiv; lra]. Qed.
Lemma real_c1 : fp32_of_real 0.999999701976776123046875 = c_c1.
Proof. unfold c_c1, of32. apply fp32_real_bits; [reflexivity | lra | cbv; unfold Rdiv; lra]. Qed.

Lemma real_ln2_hi : fp32_neg (fp32_of_real 0.693145751953125) = c_ln2_hi.
Proof.
  assert (H : fp32_of_real 0.693145751953125 = fp32_of_bits 1060205056).
  { apply fp32_real_bits; [reflexivity | lra | cbv; unfold Rdiv; lra]. }
  rewrite H. unfold c_ln2_hi, of32. apply fp32_bits_ext. vm_compute. reflexivity.
Qed.
Lemma real_ln2_lo : fp32_neg (fp32_of_real 0.000001428606765330187045037746429443359375) = c_ln2_lo.
Proof.
  assert (H : fp32_of_real 0.000001428606765330187045037746429443359375 = fp32_of_bits 901758606).
  { apply fp32_real_bits; [reflexivity | lra | cbv; unfold Rdiv; lra]. }
  rewrite H. unfold c_ln2_lo, of32. apply fp32_bits_ext. vm_compute. reflexivity.
Qed.
Lemma real_cutoff : fp32_neg (fp32_of_real 87.33654022216796875) = c_cutoff.
Proof.
  assert (H : fp32_of_real 87.33654022216796875 = fp32_of_bits 1118743631).
  { apply fp32_real_bits; [reflexivity | lra | cbv; unfold Rdiv; lra]. }
  rewrite H. unfold c_cutoff, of32. apply fp32_bits_ext. vm_compute. reflexivity.
Qed.

Lemma fp32_of_real_zero : forall r, r = 0 -> fp32_of_real r = c_zero.
Proof.
  intros r Hr0. subst r.
  unfold c_zero, of32, fp32_of_real. cbv zeta.
  assert (E : Ztrunc (scaled_mantissa radix2 fexp32 (rounded32 mode_NE 0)) = 0%Z).
  { unfold rounded32. rewrite round_0 by (apply valid_rnd_N).
    rewrite scaled_mantissa_0. apply (Ztrunc_IZR 0%Z). }
  rewrite E.
  assert (Hlt : Rlt_bool 0 0 = false) by (apply Rlt_bool_false; lra).
  rewrite Hlt. cbn [binary_normalize]. vm_compute. reflexivity.
Qed.

Lemma real_zero : fp32_of_real 0.0 = c_zero.
Proof. apply fp32_of_real_zero. lra. Qed.

Lemma real_sign : fp32_neg (fp32_of_real 0.0) = c_sign.
Proof.
  rewrite real_zero. unfold fp32_neg, c_zero, c_sign, of32. vm_compute. reflexivity.
Qed.
