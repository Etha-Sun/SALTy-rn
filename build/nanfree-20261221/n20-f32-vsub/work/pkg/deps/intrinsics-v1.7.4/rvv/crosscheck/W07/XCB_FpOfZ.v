(* cross-check worker B: QCP's fp32_of_Z (via reals) equals Flocq's computable binary_normalize (RNE, +0 for 0), |z| <= 2^32 *)
From Coq Require Import ZArith Reals Lra Lia.
From Flocq Require Import IEEE754.Binary Core.Core.
From SimpleC.SL Require Import FloatLib.
Local Open Scope R_scope.

Lemma xc_fp32_of_Z_normalize : forall z : Z, (Z.abs z <= 4294967296)%Z ->
  fp32_of_Z z = Binary.binary_normalize 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE z 0 false.
Proof.
  intros z Hz.
  unfold fp32_of_Z, fp32_of_real.
  set (r := IZR z).
  set (rr := rounded32 BinarySingleNaN.mode_NE r).
  assert (Hgen : generic_format radix2 fexp32 rr) by apply rounded32_generic.
  assert (HF : F2R ({| Fnum := Ztrunc (scaled_mantissa radix2 fexp32 rr); Fexp := cexp radix2 fexp32 rr |} : float radix2) = rr)
    by (symmetry; exact Hgen).
  assert (HF2 : F2R ({| Fnum := z; Fexp := 0 |} : float radix2) = r) by (unfold F2R; simpl; rewrite Rmult_1_r; reflexivity).
  assert (Hv : Valid_rnd (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)) by apply BinarySingleNaN.valid_rnd_round_mode.
  assert (Hfmt32 : generic_format radix2 fexp32 (bpow radix2 32)).
  { apply generic_format_bpow. unfold fexp32, SpecFloat.fexp, FLT_exp. simpl. lia. }
  assert (Hr1 : - bpow radix2 32 <= r <= bpow radix2 32).
  { unfold r. change (bpow radix2 32) with (IZR (Z.pow 2 32)). split; [rewrite <- opp_IZR|]; apply IZR_le; simpl; lia. }
  assert (Hup : rr <= bpow radix2 32).
  { unfold rr, rounded32. apply round_le_generic; [apply FLT_exp_valid; reflexivity | exact Hv | exact Hfmt32 | lra]. }
  assert (Hlo : - bpow radix2 32 <= rr).
  { unfold rr, rounded32. apply round_ge_generic; [apply FLT_exp_valid; reflexivity | exact Hv | apply generic_format_opp; exact Hfmt32 | lra]. }
  assert (Hlt : Rabs rr < bpow radix2 128).
  { assert (bpow radix2 32 < bpow radix2 128) by (apply bpow_lt; lia).
    apply Rabs_lt. lra. }
  assert (Hround_rr : round radix2 fexp32 (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) rr = rr).
  { apply round_generic; [exact Hv | exact Hgen]. }
  pose proof (binary_normalize_correct 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE
    (Ztrunc (scaled_mantissa radix2 fexp32 rr)) (cexp radix2 fexp32 rr) (Rlt_bool r 0)) as HX.
  pose proof (binary_normalize_correct 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE z 0 false) as HY.
  rewrite HF in HX. rewrite HF2 in HY.
  change (SpecFloat.fexp 24 128) with fexp32 in HX, HY.
  rewrite Hround_rr in HX.
  assert (Hr_rr : round radix2 fexp32 (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) r = rr) by reflexivity.
  rewrite Hr_rr in HY.
  assert (Hc : Rlt_bool (Rabs rr) (bpow radix2 128) = true) by (apply Rlt_bool_true; exact Hlt).
  rewrite Hc in HX, HY.
  destruct HX as [HX1 [HX2 HX3]]. destruct HY as [HY1 [HY2 HY3]].
  apply B2R_Bsign_inj; [exact HX2 | exact HY2 | congruence |].
  rewrite HX3, HY3.
  destruct (Rcompare_spec r 0) as [Hlt0|Heq0|Hgt0].
  - (* r < 0: rr <= -1 *)
    assert (Hrr1 : rr <= -1).
    { unfold rr, rounded32. apply round_le_generic; [apply FLT_exp_valid; reflexivity | exact Hv | | ].
      - replace (-1) with (- bpow radix2 0) by (simpl; lra). apply generic_format_opp. apply generic_format_bpow.
        unfold fexp32, SpecFloat.fexp, FLT_exp. simpl. lia.
      - assert (IZR z <= -1).
        { assert (z < 0)%Z by (apply lt_IZR; unfold r in Hlt0; simpl; lra). change (-1) with (IZR (-1)). apply IZR_le. lia. }
        unfold r; lra. }
    rewrite Rcompare_Lt by lra. reflexivity.
  - assert (rr = 0).
    { unfold rr, rounded32. rewrite Heq0. apply round_0. exact Hv. }
    rewrite H. rewrite Rcompare_Eq by reflexivity. rewrite Heq0. rewrite (Rlt_bool_false 0 0) by lra. reflexivity.
  - assert (Hrr1 : 1 <= rr).
    { unfold rr, rounded32. apply round_ge_generic; [apply FLT_exp_valid; reflexivity | exact Hv | | ].
      - replace 1 with (bpow radix2 0) by (simpl; lra). apply generic_format_bpow.
        unfold fexp32, SpecFloat.fexp, FLT_exp. simpl. lia.
      - assert (1 <= IZR z).
        { assert (0 < z)%Z by (apply lt_IZR; unfold r in Hgt0; simpl; lra). change 1 with (IZR 1). apply IZR_le. lia. }
        unfold r; lra. }
    rewrite Rcompare_Gt by lra. reflexivity.
Qed.
