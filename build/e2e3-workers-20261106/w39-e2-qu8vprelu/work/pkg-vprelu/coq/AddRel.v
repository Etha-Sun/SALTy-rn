(* x86 _mm256_add_ps (relation over both operand orders) versus RVV vfadd, for adding the magic bias
   (a finite non-zero constant) to a non-NaN value that may be +-0 or +-Inf. *)
From Coq Require Import ZArith List Lia Bool.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From PreluSpec Require Import FloatComm FloatLane ClampRel ClampRel2 AddMulRel.
Local Open Scope Z_scope.

Definition Mg : Z := 1262485504.   (* bits of 12582912.0f = 0x4B400000 *)

Lemma Mg_inr : inr32 Mg. Proof. unfold inr32, Mg; lia. Qed.
Lemma Mg_nonan : R.isnan32 Mg = false. Proof. vm_compute. reflexivity. Qed.
Lemma Mg_fin : Binary.is_finite_strict 24 128 (R.of32 Mg) = true. Proof. vm_compute. reflexivity. Qed.

Lemma of32_zero : forall v, inr32 v -> v mod 2147483648 = 0 -> exists s, R.of32 v = Binary.B754_zero 24 128 s.
Proof.
  intros v Hv Z. destruct (zero_cases v Hv Z) as [-> | ->].
  - exists false. vm_compute. reflexivity.
  - exists true. vm_compute. reflexivity.
Qed.

(* (zero) + (finite non-zero) does not depend on the sign of the zero, the selector, or the order *)
Lemma add_zero_fin : forall n1 n2 s1 s2 (y : fp32), Binary.is_finite_strict 24 128 y = true ->
  Binary.Bplus 24 128 eq_refl eq_refl n1 mode_NE (Binary.B754_zero 24 128 s1) y =
  Binary.Bplus 24 128 eq_refl eq_refl n2 mode_NE y (Binary.B754_zero 24 128 s2).
Proof.
  intros n1 n2 s1 s2 y Hy. destruct y as [sy|sy|sy ply Hply|sy my ey Hy']; simpl in Hy; try discriminate Hy.
  reflexivity.
Qed.

Lemma add_zero_fin' : forall n1 n2 s1 s2 (y : fp32), Binary.is_finite_strict 24 128 y = true ->
  Binary.Bplus 24 128 eq_refl eq_refl n1 mode_NE (Binary.B754_zero 24 128 s1) y =
  Binary.Bplus 24 128 eq_refl eq_refl n2 mode_NE (Binary.B754_zero 24 128 s2) y.
Proof.
  intros n1 n2 s1 s2 y Hy. destruct y as [sy|sy|sy ply Hply|sy my ey Hy']; simpl in Hy; try discriminate Hy.
  reflexivity.
Qed.

Lemma x86_add_magic : forall v v' radd, inr32 v -> inr32 v' -> R.isnan32 v = false -> R.isnan32 v' = false ->
  zq v v' -> X.ok_add_ps v Mg radd -> radd = R.rv_fadd v' Mg.
Proof.
  intros v v' radd Hv Hv' Nv Nv' Hz Hok.
  assert (NM : Binary.is_nan 24 128 (R.of32 Mg) = false) by (rewrite <- (isnan_is_nan Mg Mg_inr); exact Mg_nonan).
  assert (NV : Binary.is_nan 24 128 (R.of32 v) = false) by (rewrite <- (isnan_is_nan v Hv); exact Nv).
  assert (Fin : Binary.is_finite 24 128 (R.of32 Mg) = true).
  { pose proof Mg_fin as H. destruct (R.of32 Mg); simpl in H |- *; try discriminate H; reflexivity. }
  assert (Hrv : R.rv_fadd v' Mg = R.bits32 (Binary.Bplus 24 128 eq_refl eq_refl R.rv_nan2 mode_NE (R.of32 v') (R.of32 Mg)))
    by reflexivity.
  (* the two x86 orders both equal the RVV result, as patterns *)
  assert (Hboth :
    R.bits32 (Binary.Bplus 24 128 eq_refl eq_refl X.dn2 mode_NE (R.of32 v) (R.of32 Mg)) = R.rv_fadd v' Mg /\
    R.bits32 (Binary.Bplus 24 128 eq_refl eq_refl X.dn2 mode_NE (R.of32 Mg) (R.of32 v)) = R.rv_fadd v' Mg).
  { destruct Hz as [E | [Z1 Z2]].
    - subst v'. rewrite Hrv. split.
      + exact (f_equal R.bits32 (plus_sel_irrel X.dn2 R.rv_nan2 mode_NE (R.of32 v) (R.of32 Mg) (plus_not_nan mode_NE _ _ NV Fin))).
      + refine (f_equal R.bits32 (plus_comm_gen X.dn2 R.rv_nan2 mode_NE (R.of32 Mg) (R.of32 v) _)).
        rewrite (@bsn_plus_comm 24 128 _ _ mode_NE (Binary.B2BSN 24 128 (R.of32 Mg)) (Binary.B2BSN 24 128 (R.of32 v))).
        apply plus_not_nan; assumption.
    - destruct (of32_zero v Hv Z1) as [s1 E1]. destruct (of32_zero v' Hv' Z2) as [s2 E2].
      rewrite Hrv, E1, E2. split.
      + f_equal; try (apply add_zero_fin'; exact Mg_fin).
      + f_equal; try (symmetry; apply add_zero_fin; exact Mg_fin). }
  destruct Hok as [E | E]; subst radd; unfold X.l_add_ps, X.nan2; rewrite !isnan_same, Nv, Mg_nonan.
  - exact (proj1 Hboth).
  - exact (proj2 Hboth).
Qed.
