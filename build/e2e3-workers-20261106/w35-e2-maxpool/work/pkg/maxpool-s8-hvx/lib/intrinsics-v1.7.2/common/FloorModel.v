(* Bounded standard-libm floor contract. Only exact integer inputs are covered.
   This is a mathematical model, not a verification of a libm implementation. *)
From Coq Require Import ZArith Reals Lia Lra SpecFloat.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
Local Open Scope Z_scope.

Definition common_floor_limit : Z := 9007199254740991.
Definition common_floor_model (x : fp64) : fp64 :=
  fp64_of_Z (Zfloor (Binary.B2R 53 1024 x)).

Lemma common_integer_generic : forall n,
  -common_floor_limit <= n <= common_floor_limit ->
  generic_format radix2 fexp64 (IZR n).
Proof.
  intros n Hn. unfold fexp64.
  apply generic_format_FLT.
  apply (FLT_spec radix2 (-1074) 53 (IZR n) (Float radix2 n 0)).
  - unfold F2R; simpl. ring.
  - change (Z.abs n < 9007199254740992).
    unfold common_floor_limit in Hn. lia.
  - simpl. lia.
Qed.

Lemma common_fp64_of_Z_exact : forall n,
  -common_floor_limit <= n <= common_floor_limit ->
  Binary.B2R 53 1024 (fp64_of_Z n) = IZR n /\
  Binary.is_finite 53 1024 (fp64_of_Z n) = true.
Proof.
  intros n Hn.
  pose proof (common_integer_generic n Hn) as Hg.
  assert (Hr : rounded64 mode_NE (IZR n) = IZR n).
  { unfold rounded64. apply round_generic; [apply valid_rnd_round_mode | exact Hg]. }
  unfold fp64_of_Z, fp64_of_real. rewrite Hr.
  pose proof (Binary.binary_normalize_correct 53 1024 eq_refl eq_refl mode_NE
    (Ztrunc (scaled_mantissa radix2 fexp64 (IZR n)))
    (cexp radix2 fexp64 (IZR n)) (Rlt_bool (IZR n) 0)) as H.
  fold (fexp64) in H.
  change (generic_format radix2 fexp64 (IZR n)) in Hg.
  unfold generic_format in Hg.
  rewrite <- Hg in H.
  assert (Hround : round radix2 (fexp 53 1024)
    (round_mode mode_NE) (IZR n) = IZR n) by exact Hr.
  rewrite Hround in H.
  assert (Hb : (Rabs (IZR n) < bpow radix2 1024)%R).
  { apply Rle_lt_trans with (bpow radix2 53).
    - change (Rabs (IZR n) <= IZR 9007199254740992)%R.
      rewrite <- abs_IZR. apply IZR_le. unfold common_floor_limit in Hn. lia.
    - apply bpow_lt. lia. }
  rewrite (Rlt_bool_true _ _ Hb) in H. tauto.
Qed.

Theorem common_floor_integer : forall n,
  -common_floor_limit <= n <= common_floor_limit ->
  common_floor_model (fp64_of_Z n) = fp64_of_Z n.
Proof.
  intros n Hn. unfold common_floor_model.
  rewrite (proj1 (common_fp64_of_Z_exact n Hn)), Zfloor_IZR. reflexivity.
Qed.

Theorem common_floor_contract : forall n x,
  -common_floor_limit <= n <= common_floor_limit ->
  x = fp64_of_Z n -> common_floor_model x = x.
Proof. intros n x Hn ->. apply common_floor_integer; exact Hn. Qed.

Lemma common_floor_c09_range : forall n,
  0 <= n <= 66578 -> -common_floor_limit <= n <= common_floor_limit.
Proof. unfold common_floor_limit. lia. Qed.

Lemma common_floor_witness : common_floor_model (fp64_of_Z 1) = fp64_of_Z 1.
Proof. apply common_floor_integer. unfold common_floor_limit. lia. Qed.

(* Executable Flocq rounding toward minus infinity, including the zero sign. *)
Definition common_floor_exec (x : fp64) : fp64 :=
  Binary.Bnearbyint 53 1024 eq_refl fp64_unary_nan mode_DN x.

Lemma common_floor_exec_exact : forall n x,
  Binary.is_finite 53 1024 x = true ->
  Binary.B2R 53 1024 x = IZR n -> common_floor_exec x = x.
Proof.
  intros n x Hf Hr.
  pose proof (Binary.Bnearbyint_correct 53 1024 eq_refl
    fp64_unary_nan mode_DN x) as [Hv [Hfinite Hsign]].
  fold common_floor_exec in *.
  rewrite Hr, round_FIX_IZR in Hv.
  change (Binary.B2R 53 1024 (common_floor_exec x) = IZR (Zfloor (IZR n))) in Hv.
  rewrite Zfloor_IZR in Hv.
  assert (Hff : Binary.is_finite 53 1024 (common_floor_exec x) = true).
  { transitivity (Binary.is_finite 53 1024 x); [exact Hfinite | exact Hf]. }
  apply Binary.B2R_Bsign_inj.
  - exact Hff.
  - exact Hf.
  - congruence.
  - apply Hsign.
    change (Binary.is_nan 53 1024 (common_floor_exec x) = false).
    destruct (common_floor_exec x); simpl in Hff |- *; congruence.
Qed.

Theorem common_floor_exec_model : forall n,
  -common_floor_limit <= n <= common_floor_limit ->
  common_floor_exec (fp64_of_Z n) = common_floor_model (fp64_of_Z n).
Proof.
  intros n Hn. rewrite common_floor_integer by exact Hn.
  destruct (common_fp64_of_Z_exact n Hn) as [Hr Hf].
  apply (common_floor_exec_exact n); assumption.
Qed.

(* The C header uses fp64_eq, which also admits the other zero sign. *)
Lemma common_fp64_eq_finite : forall x y,
  Binary.is_finite 53 1024 y = true -> fp64_eq x y ->
  Binary.is_finite 53 1024 x = true.
Proof.
  intros x y Hy He.
  destruct x, y; simpl in Hy |- *; try discriminate; try reflexivity;
    unfold fp64_eq, fp64_compare, Binary.Bcompare in He; simpl in He;
    repeat match goal with b : bool |- _ => destruct b end; discriminate.
Qed.

Theorem common_floor_qcp_contract : forall n x,
  -common_floor_limit <= n <= common_floor_limit ->
  fp64_eq x (fp64_of_Z n) -> fp64_eq (common_floor_exec x) (fp64_of_Z n).
Proof.
  intros n x Hn He.
  destruct (common_fp64_of_Z_exact n Hn) as [Hr Hf].
  pose proof (common_fp64_eq_finite x (fp64_of_Z n) Hf He) as Hx.
  assert (Hreal : Binary.B2R 53 1024 x = IZR n).
  { unfold fp64_eq, fp64_compare in He.
    rewrite Binary.Bcompare_correct in He by assumption.
    rewrite Hr in He. injection He as He.
    now apply Rcompare_Eq_inv. }
  rewrite (common_floor_exec_exact n x Hx Hreal). exact He.
Qed.
