From Coq Require Import Reals ZArith Lia Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From C14 Require Import MagicReal.
Open Scope R_scope.
Local Instance precision24_positive : Prec_gt_0 24.
Proof. unfold Prec_gt_0. lia. Qed.

Definition magic32 : fp32 := fp32_of_bits 1258291200.

Lemma magic32_finite : Binary.is_finite 24 128 magic32 = true.
Proof. reflexivity. Qed.

Lemma magic32_real : Binary.B2R 24 128 magic32 = 8388608.
Proof. change (8388608 * 1 = 8388608). ring. Qed.

Lemma binary32_limit : 16777216 < bpow radix2 128.
Proof. change (16777216 < 340282366920938463463374607431768211456). lra. Qed.

Theorem binary32_magic_add_sub : forall x : fp32,
  Binary.is_finite 24 128 x = true ->
  0 <= Binary.B2R 24 128 x <= 8388608 ->
  Binary.B2R 24 128 (fp32_sub (fp32_add x magic32) magic32)
    = IZR (ZnearestE (Binary.B2R 24 128 x)) /\
  Binary.is_finite 24 128 (fp32_sub (fp32_add x magic32) magic32) = true.
Proof.
  intros x Hfinite Hx.
  pose proof (magic_add_real_closed (Binary.B2R 24 128 x) Hx) as Hround.
  pose proof (nearest_even_magic_range (Binary.B2R 24 128 x) Hx) as Hz.
  assert (HzR : 0 <= IZR (ZnearestE (Binary.B2R 24 128 x)) <= 8388608).
  { split; [apply IZR_le | apply IZR_le]; lia. }
  assert (Hplusbound : Rabs (round radix2 (FLT_exp (-149) 24) ZnearestE
      (Binary.B2R 24 128 x + 8388608)) < bpow radix2 128).
  { rewrite Rabs_pos_eq by lra. pose proof binary32_limit. lra. }
  pose proof (Binary.Bplus_correct 24 128 eq_refl eq_refl fp32_binary_nan
    mode_NE x magic32 Hfinite magic32_finite) as Hp.
  rewrite magic32_real in Hp.
  rewrite Rlt_bool_true in Hp by exact Hplusbound.
  destruct Hp as [Hp [Hpf Hps]].
  change (Binary.B2R 24 128 (fp32_add x magic32) =
    round radix2 (FLT_exp (-149) 24) ZnearestE (Binary.B2R 24 128 x + 8388608)) in Hp.
  change (Binary.is_finite 24 128 (fp32_add x magic32) = true) in Hpf.
  pose proof (Binary.Bminus_correct 24 128 eq_refl eq_refl fp32_binary_nan
    mode_NE (fp32_add x magic32) magic32 Hpf magic32_finite) as Hs.
  rewrite Hp, magic32_real in Hs.
  pose proof (magic_add_sub_real (Binary.B2R 24 128 x) Hx) as Hsubround.
  rewrite Rlt_bool_true in Hs.
  - destruct Hs as [Hs [Hsf Hss]]. split.
    + etransitivity; [exact Hs | exact Hsubround].
    + exact Hsf.
  - change (Rabs (round radix2 (FLT_exp (-149) 24) ZnearestE
      (round radix2 (FLT_exp (-149) 24) ZnearestE
        (Binary.B2R 24 128 x + 8388608) - 8388608)) < bpow radix2 128).
    rewrite Hsubround, Rabs_pos_eq by lra. pose proof binary32_limit. lra.
Qed.

Print Assumptions binary32_magic_add_sub.
