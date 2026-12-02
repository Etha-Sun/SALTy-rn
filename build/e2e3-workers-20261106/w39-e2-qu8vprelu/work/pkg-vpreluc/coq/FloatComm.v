(* Commutativity of binary32 addition and multiplication for the constant-selector NaN functions of the unified
   x86 library (dn2) and RVV library (rv_nan2): the x86 contracts of _mm256_add_ps / _mm256_mul_ps are relations that
   allow either operand order (X86Base.ok_add_ps / ok_mul_ps), so the kernel proofs need  op a b = op b a  whenever the
   result is not a NaN.  Only the Coq standard library, Flocq and the two library models are used. *)
From Coq Require Import ZArith List Lia Bool.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
Local Open Scope Z_scope.

Section BSN.
  Variable prec emax : Z.
  Context (Hprec : FLX.Prec_gt_0 prec) (Hmax : Prec_lt_emax prec emax).

  (* the NaN-less (BinarySingleNaN) operations are commutative *)
  Lemma bsn_plus_comm : forall m x y,
    BinarySingleNaN.Bplus m x y = BinarySingleNaN.Bplus m y x.
  Proof.
    intros m x y.
    destruct x as [sx|sx| |sx mx ex Hx]; destruct y as [sy|sy| |sy my ey Hy]; try reflexivity;
      simpl.
    - (* zero, zero *)
      destruct (Bool.eqb sx sy) eqn:E.
      + apply Bool.eqb_prop in E. subst. rewrite Bool.eqb_reflx. reflexivity.
      + destruct (Bool.eqb sy sx) eqn:E'.
        * apply Bool.eqb_prop in E'. subst. rewrite Bool.eqb_reflx in E. discriminate.
        * reflexivity.
    - (* inf, inf *)
      destruct (Bool.eqb sx sy) eqn:E.
      + apply Bool.eqb_prop in E. subst. rewrite Bool.eqb_reflx. reflexivity.
      + destruct (Bool.eqb sy sx) eqn:E'.
        * apply Bool.eqb_prop in E'. subst. rewrite Bool.eqb_reflx in E. discriminate.
        * reflexivity.
    - (* finite, finite *)
      unfold Fplus_naive. rewrite Z.min_comm. f_equal. apply Z.add_comm.
  Qed.

  Lemma bsn_mult_comm : forall m x y,
    BinarySingleNaN.Bmult m x y = BinarySingleNaN.Bmult m y x.
  Proof.
    intros m x y.
    destruct x as [sx|sx| |sx mx ex Hx]; destruct y as [sy|sy| |sy my ey Hy]; try reflexivity;
      try (simpl; rewrite Bool.xorb_comm; reflexivity).
    simpl. apply B2SF_inj. unfold BinarySingleNaN.Bmult.
    rewrite !B2SF_SF2B. rewrite Pos.mul_comm, Z.add_comm, Bool.xorb_comm. reflexivity.
  Qed.
End BSN.

(* ------------------------------------------------------------------ Binary (selector) level, binary32 *)
Section Bin32.
  Local Instance p24 : Prec_gt_0 24 := eq_refl.
  Local Instance p24e : Prec_lt_emax 24 128 := eq_refl.
  Local Notation BSN := (BinarySingleNaN.binary_float 24 128).

  Lemma bsn2b_sel : forall n1 n2 (z : BSN),
    z <> BinarySingleNaN.B754_nan -> Binary.BSN2B 24 128 n1 z = Binary.BSN2B 24 128 n2 z.
  Proof. intros n1 n2 [s|s| |s m e H] Hz; try reflexivity. exfalso; apply Hz; reflexivity. Qed.

  Lemma plus_sel_irrel : forall n1 n2 m (x y : fp32),
    BinarySingleNaN.Bplus m (Binary.B2BSN 24 128 x) (Binary.B2BSN 24 128 y) <> BinarySingleNaN.B754_nan ->
    Binary.Bplus 24 128 eq_refl eq_refl n1 m x y = Binary.Bplus 24 128 eq_refl eq_refl n2 m x y.
  Proof. intros n1 n2 m x y H. unfold Binary.Bplus. apply bsn2b_sel. exact H. Qed.

  Lemma plus_comm_gen : forall n1 n2 m (x y : fp32),
    BinarySingleNaN.Bplus m (Binary.B2BSN 24 128 x) (Binary.B2BSN 24 128 y) <> BinarySingleNaN.B754_nan ->
    Binary.Bplus 24 128 eq_refl eq_refl n1 m x y = Binary.Bplus 24 128 eq_refl eq_refl n2 m y x.
  Proof.
    intros n1 n2 m x y H. unfold Binary.Bplus.
    rewrite (@bsn_plus_comm 24 128 _ _ m (Binary.B2BSN 24 128 y) (Binary.B2BSN 24 128 x)).
    apply bsn2b_sel. exact H.
  Qed.

  Lemma plus_not_nan : forall m (x y : fp32),
    Binary.is_nan 24 128 x = false -> Binary.is_finite 24 128 y = true ->
    BinarySingleNaN.Bplus m (Binary.B2BSN 24 128 x) (Binary.B2BSN 24 128 y) <> BinarySingleNaN.B754_nan.
  Proof.
    intros m x y Nx Fy.
    destruct x as [sx|sx|sx pl Hpl|sx mx ex Hx]; destruct y as [sy|sy|sy ply Hply|sy my ey Hy];
      simpl in Nx, Fy; try discriminate; unfold Binary.B2BSN; intro H; simpl in H.
    - destruct (Bool.eqb sx sy); [discriminate H | destruct m; discriminate H].
    - assert (Hn := BinarySingleNaN.is_nan_binary_normalize 24 128 p24 p24e m
        (Fplus_naive sx mx ex sy my ey (Z.min ex ey)) (Z.min ex ey) (match m with mode_DN => true | _ => false end)).
      rewrite H in Hn. discriminate Hn.
  Qed.

  Lemma mult_comm_gen : forall n1 n2 m (x y : fp32),
    Binary.Bmult 24 128 eq_refl eq_refl n1 m x y = Binary.Bmult 24 128 eq_refl eq_refl n2 m y x \/
    BinarySingleNaN.Bmult m (Binary.B2BSN 24 128 x) (Binary.B2BSN 24 128 y) = BinarySingleNaN.B754_nan.
  Proof.
    intros n1 n2 m x y. unfold Binary.Bmult.
    rewrite (@bsn_mult_comm 24 128 _ _ m (Binary.B2BSN 24 128 y) (Binary.B2BSN 24 128 x)).
    destruct (BinarySingleNaN.Bmult m (Binary.B2BSN 24 128 x) (Binary.B2BSN 24 128 y)) eqn:E;
      [left; reflexivity | left; reflexivity | right; reflexivity | left; reflexivity].
  Qed.
End Bin32.
