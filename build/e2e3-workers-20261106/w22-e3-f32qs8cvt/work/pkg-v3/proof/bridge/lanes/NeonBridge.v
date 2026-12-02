(* Lane-level bridge between the NEON and RVV whole-lane functions.
   neon_eq_rvv: for output_zero_point in [-128,127] and a product x*scale that is not NaN, the two lane functions agree.
   Both sides are shown equal to clamp8(round_nearest_even(y) + zp). *)
From Coq Require Import ZArith Reals Lia Psatz List.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary.
From SimpleC.SL Require Import FloatLib.
From CvtLanes Require Import LaneBase FpCompute CvtOps RvvLanes NeonLanes RvvSpec CvtCond.
Local Open Scope Z_scope.

Lemma Zrnd_N_le : forall x y : R, (x <= y)%R -> ZnearestE x <= ZnearestE y.
Proof. intros x y H. exact (@Zrnd_le _ (valid_rnd_N _) x y H). Qed.

Lemma fp32_of_Z_small : forall n, -16777215 <= n <= 16777215 ->
  Binary.is_finite 24 128 (fp32_of_Z n) = true /\ Binary.B2R 24 128 (fp32_of_Z n) = IZR n.
Proof.
  intros n Hn.
  rewrite fp32_of_Z_normalize by lia.
  pose proof (binary_normalize_correct 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE n 0 false) as HR.
  change (SpecFloat.fexp 24 128) with fexp32 in HR.
  assert (HZ : F2R (Float radix2 n 0) = IZR n) by (unfold F2R; simpl; ring).
  assert (Hg : generic_format radix2 fexp32 (IZR n)).
  { rewrite <- HZ. apply generic_format_F2R. intros Hne.
    unfold cexp. rewrite HZ. unfold fexp32, FLT_exp.
    assert (Hmag : (mag radix2 (IZR n) <= 24)%Z).
    { apply mag_le_bpow; [apply not_0_IZR; exact Hne |].
      rewrite <- abs_IZR. replace (bpow radix2 24) with (IZR (2 ^ 24)) by (simpl; lra).
      apply IZR_lt. simpl. lia. }
    lia. }
  assert (Hr : round radix2 fexp32 (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) (IZR n) = IZR n).
  { apply round_generic; [apply BinarySingleNaN.valid_rnd_round_mode | exact Hg]. }
  rewrite HZ, Hr in HR.
  assert (Hlt : (Rabs (IZR n) < bpow radix2 128)%R).
  { rewrite <- abs_IZR. replace (bpow radix2 128) with (IZR (2 ^ 128)) by (simpl; lra).
    apply IZR_lt. simpl. lia. }
  apply Rlt_bool_true in Hlt. rewrite Hlt in HR.
  destruct HR as [H1 [H2 H3]]. split; assumption.
Qed.

Lemma cvtn_of_Z_small : forall n, -16777215 <= n <= 16777215 -> neon_vcvtnq_s32_f32 (fp32_of_Z n) = n.
Proof.
  intros n Hn. destruct (fp32_of_Z_small n Hn) as [Hf Hb].
  unfold neon_vcvtnq_s32_f32.
  remember (fp32_of_Z n) as a eqn:E.
  destruct a as [s | s | s pl Hpl | s m e He]; simpl in Hf; try discriminate.
  - simpl in Hb. change 0%R with (IZR 0) in Hb. apply eq_IZR in Hb. subst n.
    unfold f2z_rne, sat. simpl. lia.
  - assert (Hq : f2z_rne (Binary.B754_finite 24 128 s m e He) = n).
    { rewrite f2z_rne_correct by reflexivity. rewrite Hb. exact (@Zrnd_IZR _ (valid_rnd_N _) n). }
    rewrite Hq. unfold sat. lia.
Qed.

Lemma cvtn_finite : forall a, Binary.is_finite 24 128 a = true ->
  neon_vcvtnq_s32_f32 a = sat (-2147483648) 2147483647 (ZnearestE (Binary.B2R 24 128 a)).
Proof.
  intros a Hf. rewrite <- f2z_rne_correct by exact Hf.
  destruct a; simpl in Hf; try discriminate; reflexivity.
Qed.

Lemma sat_mono : forall lo hi a b, a <= b -> sat lo hi a <= sat lo hi b.
Proof. intros. unfold sat. lia. Qed.

Lemma cvtn_mono_fin : forall a b, Binary.is_finite 24 128 a = true -> Binary.is_finite 24 128 b = true ->
  (Binary.B2R 24 128 a <= Binary.B2R 24 128 b)%R -> neon_vcvtnq_s32_f32 a <= neon_vcvtnq_s32_f32 b.
Proof.
  intros a b Fa Fb H. rewrite (cvtn_finite a Fa), (cvtn_finite b Fb).
  apply sat_mono. apply Zrnd_N_le. exact H.
Qed.

Lemma cvtn_range : forall a, -2147483648 <= neon_vcvtnq_s32_f32 a <= 2147483647.
Proof.
  intros a. unfold neon_vcvtnq_s32_f32. destruct a; try (unfold sat; lia).
  destruct s; lia.
Qed.

Lemma cvtn_inf : forall s, neon_vcvtnq_s32_f32 (Binary.B754_infinity 24 128 s) = if s then -2147483648 else 2147483647.
Proof. reflexivity. Qed.

Lemma cmp_fin : forall a b, Binary.is_finite 24 128 a = true -> Binary.is_finite 24 128 b = true ->
  (fp32_compare a b = Some Datatypes.Lt /\ neon_vcvtnq_s32_f32 a <= neon_vcvtnq_s32_f32 b) \/
  (fp32_compare a b = Some Datatypes.Eq /\ neon_vcvtnq_s32_f32 a = neon_vcvtnq_s32_f32 b) \/
  (fp32_compare a b = Some Datatypes.Gt /\ neon_vcvtnq_s32_f32 b <= neon_vcvtnq_s32_f32 a).
Proof.
  intros a b Fa Fb. unfold fp32_compare. rewrite (Bcompare_correct 24 128 a b Fa Fb).
  destruct (Rcompare_spec (Binary.B2R 24 128 a) (Binary.B2R 24 128 b)) as [Hlt | Heq | Hgt].
  - left. split; [reflexivity |]. apply cvtn_mono_fin; try assumption. lra.
  - right; left. split; [reflexivity |]. apply Z.le_antisymm; apply cvtn_mono_fin; try assumption; lra.
  - right; right. split; [reflexivity |]. apply cvtn_mono_fin; try assumption. lra.
Qed.

Lemma cmp_facts : forall a b, isnan a = false -> isnan b = false ->
  (fp32_compare a b = Some Datatypes.Lt /\ neon_vcvtnq_s32_f32 a <= neon_vcvtnq_s32_f32 b) \/
  (fp32_compare a b = Some Datatypes.Eq /\ neon_vcvtnq_s32_f32 a = neon_vcvtnq_s32_f32 b) \/
  (fp32_compare a b = Some Datatypes.Gt /\ neon_vcvtnq_s32_f32 b <= neon_vcvtnq_s32_f32 a).
Proof.
  intros a b Ha Hb. unfold isnan in Ha, Hb.
  pose proof (cvtn_range a) as Ra. pose proof (cvtn_range b) as Rb.
  destruct a as [sa | sa | sa pa Hpa | sa ma ea Hea], b as [sb | sb | sb pb Hpb | sb mb eb Heb];
    simpl in Ha, Hb; try discriminate.
  all: first [ apply cmp_fin; reflexivity
             | destruct sa; destruct sb; unfold fp32_compare; cbn [Binary.Bcompare];
               repeat rewrite cvtn_inf in *;
               first [ left; split; [reflexivity | lia]
                     | right; left; split; [reflexivity | lia]
                     | right; right; split; [reflexivity | lia] ] ].
Qed.

Lemma fmax_facts : forall a s, isnan a = false -> isnan s = false ->
  isnan (rvv_vfmax_vf a s) = false /\
  neon_vcvtnq_s32_f32 (rvv_vfmax_vf a s) = Z.max (neon_vcvtnq_s32_f32 a) (neon_vcvtnq_s32_f32 s).
Proof.
  intros a s Ha Hs. unfold rvv_vfmax_vf. rewrite Ha, Hs.
  destruct (cmp_facts a s Ha Hs) as [[H1 H2] | [[H1 H2] | [H1 H2]]]; rewrite H1.
  - split; [exact Hs | lia].
  - destruct (signbit a); split; try assumption; lia.
  - split; [exact Ha | lia].
Qed.

Lemma fmin_facts : forall a s, isnan a = false -> isnan s = false ->
  isnan (rvv_vfmin_vf a s) = false /\
  neon_vcvtnq_s32_f32 (rvv_vfmin_vf a s) = Z.min (neon_vcvtnq_s32_f32 a) (neon_vcvtnq_s32_f32 s).
Proof.
  intros a s Ha Hs. unfold rvv_vfmin_vf. rewrite Ha, Hs.
  destruct (cmp_facts a s Ha Hs) as [[H1 H2] | [[H1 H2] | [H1 H2]]]; rewrite H1.
  - split; [exact Ha | lia].
  - destruct (signbit a); split; try assumption; lia.
  - split; [exact Hs | lia].
Qed.

Lemma isnan_of_finite : forall a, Binary.is_finite 24 128 a = true -> isnan a = false.
Proof. intros a H. unfold isnan. destruct a; simpl in H; try discriminate; reflexivity. Qed.

Lemma cvt_lo_facts : forall zp, -32768 <= zp <= 32767 ->
  isnan (cvt_lo zp) = false /\ neon_vcvtnq_s32_f32 (cvt_lo zp) = -128 - zp.
Proof.
  intros zp Hz. unfold cvt_lo, Z_to_fp32. split.
  - apply isnan_of_finite. apply (proj1 (fp32_of_Z_small (-128 - zp) ltac:(lia))).
  - apply cvtn_of_Z_small. lia.
Qed.

Lemma cvt_hi_facts : forall zp, -32768 <= zp <= 32767 ->
  isnan (cvt_hi zp) = false /\ neon_vcvtnq_s32_f32 (cvt_hi zp) = 127 - zp.
Proof.
  intros zp Hz. unfold cvt_hi, Z_to_fp32. split.
  - apply isnan_of_finite. apply (proj1 (fp32_of_Z_small (127 - zp) ltac:(lia))).
  - apply cvtn_of_Z_small. lia.
Qed.

Lemma rvv_cvt_eq : forall a, isnan a = false -> rvv_vfcvt_x_f a = neon_vcvtnq_s32_f32 a mod M32.
Proof.
  intros a H. unfold rvv_vfcvt_x_f. rewrite H.
  destruct a as [s | s | s pl Hpl | s m e He]; try (unfold isnan in H; simpl in H; discriminate).
  - reflexivity.
  - destruct s; reflexivity.
  - reflexivity.
Qed.


Lemma mod_of : forall a b q r, 0 <= r < b -> a = b * q + r -> a mod b = r.
Proof.
  intros a b q r Hr Ha. subst a.
  replace (b * q + r) with (r + q * b) by ring.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma rvv_narrow_small : forall i zp, -128 <= i + zp <= 127 -> -2147483648 <= i <= 2147483647 -> -32768 <= zp <= 32767 ->
  rvv_vse8 (rvv_vncvt8 (rvv_vncvt16 (rvv_vadd_vx (i mod M32) zp))) = i + zp.
Proof.
  intros i zp H1 H2 H3.
  unfold rvv_vse8, rvv_vncvt8, rvv_vncvt16, rvv_vadd_vx, s8, M32. cbv zeta.
  destruct (Z_lt_dec i 0) as [Li | Li]; destruct (Z_lt_dec (i + zp) 0) as [Lv | Lv].
  - rewrite (mod_of i 4294967296 (-1) (i + 4294967296)) by lia.
    rewrite (mod_of (i + 4294967296 + zp) 4294967296 0 (i + zp + 4294967296)) by lia.
    rewrite (mod_of (i + zp + 4294967296) 65536 65535 (i + zp + 65536)) by lia.
    rewrite (mod_of (i + zp + 65536) 256 255 (i + zp + 256)) by lia.
    rewrite (mod_of (i + zp + 256) 256 0 (i + zp + 256)) by lia.
    destruct (i + zp + 256 <? 128) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
  - rewrite (mod_of i 4294967296 (-1) (i + 4294967296)) by lia.
    rewrite (mod_of (i + 4294967296 + zp) 4294967296 1 (i + zp)) by lia.
    rewrite (mod_of (i + zp) 65536 0 (i + zp)) by lia.
    rewrite !(mod_of (i + zp) 256 0 (i + zp)) by lia.
    destruct (i + zp <? 128) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
  - rewrite (mod_of i 4294967296 0 i) by lia.
    rewrite (mod_of (i + zp) 4294967296 (-1) (i + zp + 4294967296)) by lia.
    rewrite (mod_of (i + zp + 4294967296) 65536 65535 (i + zp + 65536)) by lia.
    rewrite (mod_of (i + zp + 65536) 256 255 (i + zp + 256)) by lia.
    rewrite (mod_of (i + zp + 256) 256 0 (i + zp + 256)) by lia.
    destruct (i + zp + 256 <? 128) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
  - rewrite (mod_of i 4294967296 0 i) by lia.
    rewrite (mod_of (i + zp) 4294967296 0 (i + zp)) by lia.
    rewrite (mod_of (i + zp) 65536 0 (i + zp)) by lia.
    rewrite !(mod_of (i + zp) 256 0 (i + zp)) by lia.
    destruct (i + zp <? 128) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
Qed.

Lemma rvv_lane_formula : forall zp sc x, -32768 <= zp <= 32767 -> isnan (fp32_mul x sc) = false ->
  cvt_rvv_lane zp sc x = sat (-128) 127 (neon_vcvtnq_s32_f32 (fp32_mul x sc) + zp).
Proof.
  intros zp sc x Hz Hn.
  destruct (cvt_lo_facts zp Hz) as [N1 C1]. destruct (cvt_hi_facts zp Hz) as [N2 C2].
  set (y := fp32_mul x sc) in *.
  destruct (fmax_facts y (cvt_lo zp) Hn N1) as [Nm Cm].
  destruct (fmin_facts (rvv_vfmax_vf y (cvt_lo zp)) (cvt_hi zp) Nm N2) as [Nn Cn].
  unfold cvt_rvv_lane, rvv_vfmul_vf. fold y.
  rewrite (rvv_cvt_eq _ Nn). rewrite Cn, Cm, C1, C2.
  pose proof (cvtn_range y) as Ry.
  rewrite rvv_narrow_small; unfold sat in *; lia.
Qed.

Lemma rvv_lane_nan : forall zp sc x, -32768 <= zp <= 32767 -> isnan (fp32_mul x sc) = true ->
  cvt_rvv_lane zp sc x = -128.
Proof.
  intros zp sc x Hz Hn.
  destruct (cvt_lo_facts zp Hz) as [N1 C1]. destruct (cvt_hi_facts zp Hz) as [N2 C2].
  assert (Em : rvv_vfmax_vf (fp32_mul x sc) (cvt_lo zp) = cvt_lo zp).
  { unfold rvv_vfmax_vf. rewrite Hn, N1. reflexivity. }
  destruct (fmin_facts (cvt_lo zp) (cvt_hi zp) N1 N2) as [Nn Cn].
  unfold cvt_rvv_lane, rvv_vfmul_vf. rewrite Em.
  rewrite (rvv_cvt_eq _ Nn). rewrite Cn, C1, C2.
  rewrite rvv_narrow_small; unfold sat in *; lia.
Qed.

Lemma neon_lane_nan : forall zp sc x, isnan (fp32_mul x sc) = true ->
  cvt_neon_lane zp sc x = sat (-128) 127 (sat (-32768) 32767 zp).
Proof.
  intros zp sc x Hn. unfold cvt_neon_lane, neon_vmulq_f32.
  unfold isnan in Hn.
  destruct (fp32_mul x sc) as [s | s | s pl Hpl | s m e He]; simpl in Hn; try discriminate.
  unfold neon_vqmovn_s16, neon_vqaddq_s16, neon_vqmovn_s32, neon_vcvtnq_s32_f32, f2z_rne, sat. simpl. lia.
Qed.

Theorem neon_eq_rvv : forall zp sc x, -128 <= zp <= 127 -> isnan (fp32_mul x sc) = false ->
  cvt_neon_lane zp sc x = cvt_rvv_lane zp sc x.
Proof.
  intros zp sc x Hz Hn.
  rewrite rvv_lane_formula by (try assumption; lia).
  unfold cvt_neon_lane, neon_vmulq_f32, neon_vqmovn_s16, neon_vqaddq_s16, neon_vqmovn_s32.
  set (i := neon_vcvtnq_s32_f32 (fp32_mul x sc)).
  unfold sat. lia.
Qed.

Theorem neon_eq_rvv_wide : forall zp sc x, -32640 <= zp <= 32640 -> isnan (fp32_mul x sc) = false ->
  cvt_neon_lane zp sc x = cvt_rvv_lane zp sc x.
Proof.
  intros zp sc x Hz Hn.
  rewrite rvv_lane_formula by (try assumption; lia).
  unfold cvt_neon_lane, neon_vmulq_f32, neon_vqmovn_s16, neon_vqaddq_s16, neon_vqmovn_s32.
  set (i := neon_vcvtnq_s32_f32 (fp32_mul x sc)).
  unfold sat. lia.
Qed.

Theorem neon_list_eq_rvv_list : forall zp sc A, -128 <= zp <= 127 -> no_nan_prod sc A ->
  cvt_neon_list zp sc A = cvt_rvv_list zp sc A.
Proof.
  intros zp sc A Hz Hn. unfold cvt_neon_list, cvt_rvv_list. apply map_ext_in.
  intros x Hx. apply neon_eq_rvv; [exact Hz|]. unfold no_nan_prod in Hn. rewrite Forall_forall in Hn. exact (Hn x Hx).
Qed.
