From Coq Require Import ZArith Reals Lia Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From NeonLib Require Import NeonLibFacts.
Open Scope R_scope.

Definition fp_sign (u : Z) := Z.leb 2147483648 u.
Definition fp_man (u : Z) := (u mod 8388608)%Z.
Definition fp_exp (u : Z) := ((u / 8388608) mod 256)%Z.
Definition raw32 (u : Z) : Binary.full_float :=
  if Zeq_bool (fp_exp u) 0 then
    match fp_man u with
    | Z0 => Binary.F754_zero (fp_sign u)
    | Zpos m => Binary.F754_finite (fp_sign u) m (-149)
    | Zneg _ => Binary.F754_nan false xH
    end
  else if Zeq_bool (fp_exp u) 255 then
    match fp_man u with
    | Z0 => Binary.F754_infinity (fp_sign u)
    | Zpos m => Binary.F754_nan (fp_sign u) m
    | Zneg _ => Binary.F754_nan false xH
    end
  else match (fp_man u + 8388608)%Z with
    | Zpos m => Binary.F754_finite (fp_sign u) m (fp_exp u + (-149) - 1)
    | _ => Binary.F754_nan false xH
    end.

Lemma raw32_is_bits_decoder : forall u,
  Bits.binary_float_of_bits_aux 23 8 u = raw32 u.
Proof.
  intro u. unfold Bits.binary_float_of_bits_aux, Bits.split_bits,
    raw32, fp_man, fp_exp, fp_sign. reflexivity.
Qed.

Definition fp_mag_real (u : Z) : R :=
  if Zeq_bool (fp_exp u) 0 then IZR (fp_man u) * bpow radix2 (-149)
  else if Zeq_bool (fp_exp u) 255 then 0
  else IZR (fp_man u + 8388608) * bpow radix2 (fp_exp u - 150).

Lemma decode32_view : forall u,
  Binary.B2R 24 128 (of32 u) =
    (if fp_sign u then - fp_mag_real u else fp_mag_real u) /\
  Binary.is_finite 24 128 (of32 u) = negb (Zeq_bool (fp_exp u) 255) /\
  Binary.Bsign 24 128 (of32 u) = fp_sign u.
Proof.
  intro u.
  assert (Hm : (0 <= fp_man u < 8388608)%Z).
  { unfold fp_man. apply Z.mod_pos_bound. lia. }
  unfold of32, fp32_of_bits, Bits.b32_of_bits, Bits.binary_float_of_bits.
  rewrite Binary.B2R_FF2B, Binary.is_finite_FF2B, Binary.Bsign_FF2B.
  rewrite raw32_is_bits_decoder.
  unfold raw32, fp_mag_real.
  replace (fp_exp u + -149 - 1)%Z with (fp_exp u-150)%Z by lia.
  destruct (Zeq_bool (fp_exp u) 0) eqn:E0.
  - assert (E255 : Zeq_bool (fp_exp u) 255 = false)
      by (apply Zeq_bool_eq in E0; rewrite E0; reflexivity).
    rewrite E255.
    destruct (fp_man u) as [|m|m] eqn:Em; try lia;
      destruct (fp_sign u); cbn [Binary.FF2R Binary.is_finite_FF Binary.sign_FF F2R cond_Zopp];
      repeat split; try reflexivity; unfold F2R; cbn [Fnum Fexp]; rewrite ?opp_IZR; ring.
  - destruct (Zeq_bool (fp_exp u) 255) eqn:E255.
    + destruct (fp_man u) as [|m|m] eqn:Em; try lia;
        destruct (fp_sign u); cbn [Binary.FF2R Binary.is_finite_FF Binary.sign_FF];
        repeat split; try reflexivity; ring.
    + remember (fp_man u+8388608)%Z as m eqn:Em.
      destruct m as [|m|m]; try lia.
      destruct (fp_sign u); cbn [Binary.FF2R Binary.is_finite_FF Binary.sign_FF F2R cond_Zopp];
        repeat split; try reflexivity; unfold F2R; cbn [Fnum Fexp]; rewrite ?opp_IZR; ring.
Qed.

Lemma fp_fields_low : forall u,
  fp_man (u mod 2147483648) = fp_man u /\
  fp_exp (u mod 2147483648) = fp_exp u.
Proof.
  intro u. unfold fp_man, fp_exp. split.
  - change ((u mod (256*8388608)) mod 8388608 = u mod 8388608)%Z.
    apply Zmod_mod_mult; lia.
  - change (((u mod (8388608*256)) / 8388608) mod 256 = (u / 8388608) mod 256)%Z.
    rewrite Zdiv_mod_mult by lia. apply Z.mod_mod. lia.
Qed.

Lemma fp_mag_real_low : forall u,
  fp_mag_real (u mod 2147483648) = fp_mag_real u.
Proof.
  intro u. destruct (fp_fields_low u) as [Hm He].
  unfold fp_mag_real. rewrite Hm, He. reflexivity.
Qed.


Lemma low32_real : forall u,
  Binary.B2R 24 128 (of32 (u mod 2147483648)) = fp_mag_real u.
Proof.
  intro u. destruct (decode32_view (u mod 2147483648)) as [Hr _].
  assert (Hb : fp_sign (u mod 2147483648) = false).
  { unfold fp_sign. apply Z.leb_gt. pose proof (Z.mod_pos_bound u 2147483648 ltac:(lia)). lia. }
  rewrite Hb, fp_mag_real_low in Hr. exact Hr.
Qed.

Lemma small_code_finite_real : forall u,
  (0 <= u <= 1258291200)%Z ->
  Binary.is_finite 24 128 (of32 u) = true /\
  0 <= Binary.B2R 24 128 (of32 u) <= 8388608.
Proof.
  intros u Hu.
  assert (Hm : (0 <= fp_man u < 8388608)%Z).
  { unfold fp_man. apply Z.mod_pos_bound. lia. }
  assert (Hdiv : (0 <= u / 8388608 <= 150)%Z).
  { split; [apply Z.div_pos; lia|]. apply Z.div_le_upper_bound; lia. }
  assert (He : fp_exp u = (u/8388608)%Z).
  { unfold fp_exp. apply Z.mod_small. lia. }
  assert (Hsign : fp_sign u = false) by (unfold fp_sign; apply Z.leb_gt; lia).
  assert (H255 : Zeq_bool (fp_exp u) 255 = false).
  { destruct (Zeq_bool (fp_exp u) 255) eqn:E; [apply Zeq_bool_eq in E; lia|reflexivity]. }
  destruct (decode32_view u) as [Hr [Hf Hs]].
  rewrite H255 in Hf. split; [exact Hf|].
  rewrite Hr, Hsign. unfold fp_mag_real. rewrite H255.
  destruct (Z.eq_dec (fp_exp u) 150) as [E|E].
  - assert (HuE : u = 1258291200%Z).
    { pose proof (Z.div_mod u 8388608 ltac:(lia)). unfold fp_man in Hm. nia. }
    subst u. change (0 <= 8388608 * 1 <= 8388608). lra.
  - destruct (Zeq_bool (fp_exp u) 0) eqn:E0.
    + assert (HmR : 0 <= IZR (fp_man u) <= 8388608).
      { split; apply IZR_le; lia. }
      pose proof (bpow_gt_0 radix2 (-149)) as Hp.
      assert (Hp1 : bpow radix2 (-149) <= 1).
      { change (bpow radix2 (-149) <= bpow radix2 0). apply bpow_le. lia. }
      nra.
    + assert (HmR : 0 <= IZR (fp_man u+8388608) <= 16777216).
      { split; apply IZR_le; lia. }
      pose proof (bpow_gt_0 radix2 (fp_exp u-150)) as Hp.
      assert (Hp1 : bpow radix2 (fp_exp u-150) <= /2).
      { change (bpow radix2 (fp_exp u-150) <= bpow radix2 (-1)). apply bpow_le. lia. }
      nra.
Qed.

Definition restore_bits (u r : Z) := Z.lor (Z.land r 2147483647) (Z.land u 2147483648).

Lemma restore_bits_low : forall u r,
  (restore_bits u r mod 2147483648 = r mod 2147483648)%Z.
Proof.
  intros u r. change (2147483648%Z) with (2^31)%Z.
  rewrite <- !Z.land_ones by lia.
  change (Z.ones 31) with 2147483647%Z.
  unfold restore_bits. rewrite Z.land_lor_distr_l.
  rewrite <- !Z.land_assoc.
  change (Z.land 2147483647 2147483647) with 2147483647%Z.
  change (Z.land 2147483648 2147483647) with 0%Z.
  rewrite Z.land_0_r, Z.lor_0_r. reflexivity.
Qed.

Lemma restore_bits_range : forall u r,
  (0 <= u < 4294967296)%Z -> (0 <= r < 4294967296)%Z ->
  (0 <= restore_bits u r < 4294967296)%Z.
Proof.
  intros u r Hu Hr. unfold restore_bits. apply lor_range32;
  apply land_range32; lia.
Qed.

Lemma restore_bits_sign : forall u r,
  (0 <= u < 4294967296)%Z -> (0 <= r < 4294967296)%Z ->
  fp_sign (restore_bits u r) = fp_sign u.
Proof.
  intros u r Hu Hr. unfold fp_sign.
  rewrite <- !testbit31 by (try assumption; apply restore_bits_range; assumption).
  unfold restore_bits. rewrite Z.lor_spec, !Z.land_spec.
  change (Z.testbit 2147483647 31) with false.
  change (Z.testbit 2147483648 31) with true.
  destruct (Z.testbit r 31), (Z.testbit u 31); reflexivity.
Qed.

Lemma restore_bits_view : forall u r,
  (0 <= u < 4294967296)%Z -> (0 <= r < 4294967296)%Z ->
  Binary.B2R 24 128 (of32 (restore_bits u r)) =
    (if fp_sign u then -fp_mag_real r else fp_mag_real r) /\
  Binary.is_finite 24 128 (of32 (restore_bits u r)) = Binary.is_finite 24 128 (of32 r).
Proof.
  intros u r Hu Hr.
  destruct (fp_fields_low (restore_bits u r)) as [Hm He].
  rewrite restore_bits_low in Hm, He.
  destruct (fp_fields_low r) as [HmR HeR].
  assert (HM : fp_man (restore_bits u r) = fp_man r) by congruence.
  assert (HE : fp_exp (restore_bits u r) = fp_exp r) by congruence.
  destruct (decode32_view (restore_bits u r)) as [Hreal [Hfin _]].
  destruct (decode32_view r) as [_ [HfinR _]].
  split.
  - rewrite Hreal, restore_bits_sign by assumption.
    unfold fp_mag_real. rewrite HM, HE. reflexivity.
  - rewrite Hfin, HfinR, HE. reflexivity.
Qed.

Lemma fp_mag_real_nonneg : forall u, 0 <= fp_mag_real u.
Proof.
  intro u. assert (Hm : (0 <= fp_man u)%Z).
  { unfold fp_man. apply Z.mod_pos_bound. lia. }
  assert (HmR : 0 <= IZR (fp_man u)) by (apply IZR_le; lia).
  assert (HmR2 : 0 <= IZR (fp_man u+8388608)) by (apply IZR_le; lia).
  unfold fp_mag_real. destruct (Zeq_bool (fp_exp u) 0); [|destruct (Zeq_bool (fp_exp u) 255)];
    try lra; apply Rmult_le_pos; try assumption; apply bpow_ge_0.
Qed.

Lemma fp_mag_real_abs : forall u,
  fp_mag_real u = Rabs (Binary.B2R 24 128 (of32 u)).
Proof.
  intro u. destruct (decode32_view u) as [H _]. rewrite H.
  destruct (fp_sign u); [rewrite Rabs_Ropp|];
    rewrite Rabs_pos_eq by apply fp_mag_real_nonneg; reflexivity.
Qed.
