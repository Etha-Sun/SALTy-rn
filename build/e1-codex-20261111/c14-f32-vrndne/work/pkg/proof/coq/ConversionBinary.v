From Coq Require Import Reals ZArith Lia Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From C14 Require Import MagicReal RneDivision.
Open Scope R_scope.
Local Instance precision24_positive : Prec_gt_0 24.
Proof. unfold Prec_gt_0. lia. Qed.

Lemma signed_cell_roundtrip : forall z : Z,
  (-2147483648 <= z < 2147483648)%Z -> s32 (u32 z) = z.
Proof.
  intros z Hz. unfold s32, u32. rewrite Z.mod_mod by lia.
  destruct (Z_lt_dec z 0).
  - assert (Hm : (z mod 4294967296 = z + 4294967296)%Z).
    { symmetry. apply Z.mod_unique with (q := (-1)%Z); lia. }
    rewrite Hm.
    assert (Hb : (z + 4294967296 <? 2147483648)%Z = false)
      by (apply Z.ltb_ge; lia).
    rewrite Hb. lia.
  - rewrite Z.mod_small by lia.
    assert (Hb : (z <? 2147483648)%Z = true) by (apply Z.ltb_lt; lia).
    rewrite Hb. reflexivity.
Qed.

Lemma nearest_even_signed_magic_range : forall x : R,
  -8388608 <= x <= 8388608 ->
  (-8388608 <= ZnearestE x <= 8388608)%Z.
Proof.
  intros x Hx.
  pose proof (Zrnd_le ZnearestE (IZR (-8388608)) x (proj1 Hx)) as Hl.
  pose proof (Zrnd_le ZnearestE x (IZR 8388608) (proj2 Hx)) as Hu.
  rewrite (Zrnd_IZR ZnearestE (-8388608)) in Hl.
  rewrite (Zrnd_IZR ZnearestE 8388608) in Hu. lia.
Qed.

Lemma normalize_small_integer_real : forall q : Z,
  (Z.abs q < 16777216)%Z ->
  let y := Binary.binary_normalize 24 128 eq_refl eq_refl mode_NE q 0 false in
  Binary.B2R 24 128 y = IZR q /\ Binary.is_finite 24 128 y = true.
Proof.
  intros q Hq.
  assert (Hround : round radix2 (FLT_exp (-149) 24) ZnearestE
    (F2R (Float radix2 q 0)) = IZR q).
  { change (round radix2 (FLT_exp (-149) 24) ZnearestE (IZR q * 1) = IZR q).
    rewrite Rmult_1_r.
    apply (round_generic radix2 (FLT_exp (-149) 24) ZnearestE).
    apply binary32_small_integer_format. exact Hq. }
  pose proof (Binary.binary_normalize_correct 24 128 eq_refl eq_refl
    mode_NE q 0 false) as Hn.
  rewrite Rlt_bool_true in Hn.
  - destruct Hn as [Hn [Hnf Hns]]. split; [etransitivity; [exact Hn | exact Hround] | exact Hnf].
  - change (Rabs (round radix2 (FLT_exp (-149) 24) ZnearestE
      (F2R (Float radix2 q 0))) < bpow radix2 128).
    rewrite Hround, <- abs_IZR.
    assert (Hqr : IZR (Z.abs q) < 16777216) by (apply IZR_lt; exact Hq).
    assert (Hlimit : 16777216 < bpow radix2 128).
    { change (16777216 < 340282366920938463463374607431768211456). lra. }
    lra.
Qed.

Lemma finite_fcvt_cell : forall x : fp32,
  Binary.is_finite 24 128 x = true ->
  rv_fcvt_x_f (bits32 x) = u32 (clampZ (-2147483648) 2147483647 (f2z_rne x)).
Proof.
  intros x Hx. unfold rv_fcvt_x_f. rewrite of32_bits32.
  destruct x; try discriminate; reflexivity.
Qed.

Theorem finite_conversion_roundtrip : forall x : fp32,
  Binary.is_finite 24 128 x = true ->
  -8388608 <= Binary.B2R 24 128 x <= 8388608 ->
  let y := of32 (rv_fcvt_f_x (rv_fcvt_x_f (bits32 x))) in
  Binary.B2R 24 128 y = IZR (ZnearestE (Binary.B2R 24 128 x)) /\
  Binary.is_finite 24 128 y = true.
Proof.
  intros x Hfinite Hx.
  rewrite finite_fcvt_cell by exact Hfinite.
  rewrite finite_f2z_rne_real by exact Hfinite.
  pose proof (nearest_even_signed_magic_range _ Hx) as Hz.
  unfold clampZ. rewrite Z.min_r by lia. rewrite Z.max_r by lia.
  unfold rv_fcvt_f_x. rewrite signed_cell_roundtrip by lia.
  rewrite of32_bits32. apply normalize_small_integer_real.
  apply Z.abs_lt. lia.
Qed.

Print Assumptions finite_conversion_roundtrip.
