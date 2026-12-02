From Coq Require Import Reals ZArith Lia Lra Bool.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C14 Require Import RvvLane RvvMask MagicReal MagicBinary MagicSwap BitsBridge NeonLane NeonArithmetic ConversionBinary.
Open Scope R_scope.

Definition observed (a b : fp32) : Prop := fp32_eq a b \/ (fp32_isNaN a /\ fp32_isNaN b).

Lemma abs_bits_low : forall u, nl_fabs u = (u mod 2147483648)%Z.
Proof.
  intro u. unfold nl_fabs.
  change (Z.land u (u32 2147483647) = u mod 2147483648)%Z.
  apply magnitude_mod.
Qed.

Lemma restore_bits_nan : forall u r,
  (0 <= u < 4294967296)%Z -> (0 <= r < 4294967296)%Z ->
  isnan (restore_bits u r) = isnan r.
Proof.
  intros u r Hu Hr. rewrite <- !isnan_arith by (try assumption; apply restore_bits_range; assumption).
  rewrite restore_bits_low. reflexivity.
Qed.

Lemma neon_lane_large : forall sw u,
  (0 <= u < 4294967296)%Z -> isnan u = false ->
  (1258291200 < u mod 2147483648)%Z -> neon_lane sw u = u.
Proof.
  intros sw u Hu Hnan Hlarge. unfold neon_lane.
  change (isnan 1258291200) with false. rewrite Hnan. cbn [orb].
  rewrite !abs_bits_low. change (1258291200 mod 2147483648)%Z with 1258291200%Z.
  assert (Hcmp : (1258291200 <? u mod 2147483648)%Z=true) by (apply Z.ltb_lt; lia).
  rewrite Hcmp. change (Z.lor 4294967295 2147483648) with 4294967295%Z.
  unfold nl_bsl32. change (Z.lxor 4294967295 4294967295) with 0%Z.
  rewrite Z.land_0_l, Z.lor_0_r, Z.land_comm.
  replace 4294967295%Z with (Z.ones 32) by reflexivity.
  rewrite Z.land_ones by lia. apply Z.mod_small. exact Hu.
Qed.

Lemma neon_lane_small : forall sw u,
  (0 <= u < 4294967296)%Z -> (u mod 2147483648 <= 1258291200)%Z ->
  neon_lane sw u = restore_bits u (neon_magic_bits sw (u mod 2147483648)).
Proof.
  intros sw u Hu Hsmall.
  assert (Hnan : isnan u = false).
  { rewrite <- isnan_arith by assumption. apply Z.ltb_ge. lia. }
  unfold neon_lane. change (isnan 1258291200) with false. rewrite Hnan. cbn [orb].
  rewrite !abs_bits_low. change (1258291200 mod 2147483648)%Z with 1258291200%Z.
  assert (Hcmp : (1258291200 <? u mod 2147483648)%Z=false) by (apply Z.ltb_ge; lia).
  rewrite Hcmp. change (Z.lor 0 2147483648) with 2147483648%Z.
  unfold nl_bsl32, restore_bits, neon_magic_bits.
  change (Z.lxor 2147483648 4294967295) with 2147483647%Z.
  rewrite (Z.land_comm 2147483648 u), Z.lor_comm, (Z.land_comm 2147483647).
  reflexivity.
Qed.

Lemma nearest_even_opp : forall x, ZnearestE (-x) = (-ZnearestE x)%Z.
Proof.
  intro x. rewrite Znearest_opp. f_equal. unfold Znearest.
  rewrite Z.even_opp, Z.even_add. cbn [Z.even].
  destruct (Z.even (Zfloor x)); reflexivity.
Qed.

Lemma finite_real_equal : forall a b,
  Binary.is_finite 24 128 a = true -> Binary.is_finite 24 128 b = true ->
  Binary.B2R 24 128 a = Binary.B2R 24 128 b -> fp32_eq a b.
Proof.
  intros a b Ha Hb H. unfold fp32_eq, fp32_compare.
  rewrite Binary.Bcompare_correct by assumption.
  rewrite H, Rcompare_Eq by reflexivity. reflexivity.
Qed.

Lemma original_magnitude_view : forall u,
  Binary.B2R 24 128 (RvvModel.of32 u) =
    if fp_sign u then - Binary.B2R 24 128 (RvvModel.of32 (u mod 2147483648))
    else Binary.B2R 24 128 (RvvModel.of32 (u mod 2147483648)).
Proof.
  intro u. rewrite low32_real. exact (proj1 (decode32_view u)).
Qed.

Lemma original_magnitude_finite : forall u,
  Binary.is_finite 24 128 (RvvModel.of32 u) = Binary.is_finite 24 128 (RvvModel.of32 (u mod 2147483648)).
Proof.
  intro u. destruct (decode32_view u) as [_ [H _]].
  destruct (decode32_view (u mod 2147483648)) as [_ [Hlow _]].
  destruct (fp_fields_low u) as [_ He]. rewrite H, Hlow, He. reflexivity.
Qed.

Lemma nearest_signed_abs : forall (s : bool) (x : R),
  0 <= x <= 8388608 ->
  Rabs (IZR (ZnearestE (if s then -x else x))) = IZR (ZnearestE x).
Proof.
  intros s x Hx. pose proof (nearest_even_magic_range x Hx) as Hz.
  assert (HzR : 0 <= IZR (ZnearestE x)) by (apply IZR_le; lia).
  destruct s; [rewrite nearest_even_opp, opp_IZR, Rabs_Ropp|];
    rewrite Rabs_pos_eq by assumption; reflexivity.
Qed.

Theorem small_lane_equivalence : forall sw u,
  (0 <= u < 4294967296)%Z -> (u mod 2147483648 <= 1258291200)%Z ->
  fp32_eq (RvvModel.of32 (neon_lane sw u)) (RvvModel.of32 (rnd_rvv_lane u)).
Proof.
  intros sw u Hu Hsmall.
  pose proof (Z.mod_pos_bound u 2147483648 ltac:(lia)) as Hlow.
  destruct (small_code_finite_real (u mod 2147483648) ltac:(lia)) as [Hmf Hmr].
  assert (Huf : Binary.is_finite 24 128 (RvvModel.of32 u) = true).
  { rewrite original_magnitude_finite. assumption. }
  assert (Hur : -8388608 <= Binary.B2R 24 128 (RvvModel.of32 u) <= 8388608).
  { rewrite original_magnitude_view. destruct (fp_sign u); lra. }
  pose proof (finite_conversion_roundtrip (RvvModel.of32 u) Huf Hur) as HC.
  rewrite bits32_of32 in HC by assumption. cbn zeta in HC. destruct HC as [HC HCF].
  destruct (magic_result_correct sw (RvvModel.of32 (u mod 2147483648)) Hmf Hmr) as [HA HAF].
  rewrite neon_lane_small by assumption.
  rewrite neon_magic_bits_correct by lia.
  unfold rnd_rvv_lane. rewrite rnd_mask_threshold.
  assert (HM : (u mod 2147483648 <=? 1258291200)%Z=true) by (apply Z.leb_le; assumption).
  rewrite HM. change (1 =? 0)%Z with false.
  fold (restore_bits u (rv_fcvt_f_x (rv_fcvt_x_f u))).
  change (fp32_eq (RvvModel.of32 (restore_bits u (RvvModel.bits32
    (magic_result sw (RvvModel.of32 (u mod 2147483648))))))
    (RvvModel.of32 (restore_bits u (rv_fcvt_f_x (rv_fcvt_x_f u))))).
  pose proof (bits32_range (magic_result sw (RvvModel.of32 (u mod 2147483648)))) as HArange.
  assert (HCrange : (0 <= rv_fcvt_f_x (rv_fcvt_x_f u) < 4294967296)%Z).
  { unfold rv_fcvt_f_x. apply bits32_range. }
  destruct (restore_bits_view u (RvvModel.bits32 (magic_result sw (RvvModel.of32 (u mod 2147483648)))) Hu HArange) as [HRA HFA].
  destruct (restore_bits_view u (rv_fcvt_f_x (rv_fcvt_x_f u)) Hu HCrange) as [HRC HFC].
  rewrite of32_bits32 in HFA.
  apply finite_real_equal; [rewrite HFA; assumption | rewrite HFC; assumption |].
  rewrite HRA, HRC, !fp_mag_real_abs, of32_bits32, HA, HC, (original_magnitude_view u).
  rewrite nearest_signed_abs by assumption.
  pose proof (nearest_even_magic_range _ Hmr) as Hz.
  assert (HzR : 0 <= IZR (ZnearestE (Binary.B2R 24 128 (RvvModel.of32 (u mod 2147483648)))))
    by (apply IZR_le; lia).
  rewrite Rabs_pos_eq by exact HzR. reflexivity.
Qed.

Lemma nan_fbin_left : forall f u v,
  (0 <= u < 4294967296)%Z -> (0 <= v < 4294967296)%Z ->
  isnan u = true -> isnan v = false ->
  (0 <= nl_fbin f u v < 4294967296)%Z /\ isnan (nl_fbin f u v) = true.
Proof.
  intros f u v Hu Hv Hnu Hnv. unfold nl_fbin, nl_procnan.
  rewrite (issnan_nonnan v Hnv), Hnu.
  destruct (issnan u); simpl.
  - split; [apply quiet_range | apply isnan_quiet]; assumption.
  - auto.
Qed.

Lemma nan_fbin_right : forall f u v,
  (0 <= u < 4294967296)%Z -> (0 <= v < 4294967296)%Z ->
  isnan u = false -> isnan v = true ->
  (0 <= nl_fbin f u v < 4294967296)%Z /\ isnan (nl_fbin f u v) = true.
Proof.
  intros f u v Hu Hv Hnu Hnv. unfold nl_fbin, nl_procnan.
  rewrite (issnan_nonnan u Hnu), Hnu, Hnv.
  destruct (issnan v); simpl.
  - split; [apply quiet_range | apply isnan_quiet]; assumption.
  - auto.
Qed.

Lemma neon_lane_nan : forall sw u,
  (0 <= u < 4294967296)%Z -> isnan u = true ->
  (0 <= neon_lane sw u < 4294967296)%Z /\ isnan (neon_lane sw u) = true.
Proof.
  intros sw u Hu Hnan.
  pose proof (Z.mod_pos_bound u 2147483648 ltac:(lia)) as Hlow.
  assert (Hnanlow : isnan (u mod 2147483648) = true).
  { rewrite <- isnan_arith by lia. rewrite Z.mod_small by lia.
    rewrite isnan_arith by assumption. exact Hnan. }
  assert (HA : (0 <= (if sw then nl_fadd 1258291200 (u mod 2147483648)
      else nl_fadd (u mod 2147483648) 1258291200) < 4294967296)%Z /\
      isnan (if sw then nl_fadd 1258291200 (u mod 2147483648)
      else nl_fadd (u mod 2147483648) 1258291200) = true).
  { destruct sw; [apply nan_fbin_right | apply nan_fbin_left]; try assumption; try lia; reflexivity. }
  destruct HA as [HAr HAn].
  pose proof (nan_fbin_left fp32_sub _ 1258291200 HAr ltac:(lia) HAn eq_refl) as [HSr HSn].
  assert (E : neon_lane sw u = restore_bits u (neon_magic_bits sw (u mod 2147483648))).
  { unfold neon_lane. change (isnan 1258291200) with false. rewrite Hnan. cbn [orb].
    rewrite !abs_bits_low. change (Z.lor 0 2147483648) with 2147483648%Z.
    unfold nl_bsl32, restore_bits, neon_magic_bits.
    change (Z.lxor 2147483648 4294967295) with 2147483647%Z.
    rewrite (Z.land_comm 2147483648 u), Z.lor_comm, (Z.land_comm 2147483647). reflexivity. }
  rewrite E. split.
  - apply restore_bits_range; assumption.
  - rewrite restore_bits_nan by assumption. exact HSn.
Qed.

Lemma self_nonnan_eq : forall x,
  Binary.is_nan 24 128 x = false -> fp32_eq x x.
Proof.
  intros x H. destruct x as [s|s|s p h|s m e h];
    try discriminate; try (destruct s; reflexivity).
  apply finite_real_equal; reflexivity.
Qed.

Theorem all_binary32_lane_equivalence : forall sw x,
  observed (RvvModel.of32 (neon_lane sw (RvvModel.bits32 x)))
    (RvvModel.of32 (rnd_rvv_lane (RvvModel.bits32 x))).
Proof.
  intros sw x. set (u:=RvvModel.bits32 x).
  assert (Hu : (0 <= u < 4294967296)%Z) by (apply bits32_range).
  destruct (isnan u) eqn:Hnan.
  - destruct (neon_lane_nan sw u Hu Hnan) as [HAr HAn].
    assert (HN32 : isnan32 u=true).
    { unfold isnan32. rewrite isnan_arith by assumption. assumption. }
    rewrite rvv_nan_passthrough by exact HN32. right. split;
      unfold fp32_isNaN; apply nan_of32; lia || assumption.
  - destruct (Z_le_dec (u mod 2147483648) 1258291200).
    + left. apply small_lane_equivalence; assumption.
    + rewrite neon_lane_large by (assumption || lia).
      rewrite rvv_large_passthrough by lia. left.
      apply self_nonnan_eq.
      destruct (Binary.is_nan 24 128 (RvvModel.of32 u)) eqn:E; [|reflexivity].
      apply bits_nan in E. rewrite bits32_of32 in E by assumption. congruence.
Qed.
