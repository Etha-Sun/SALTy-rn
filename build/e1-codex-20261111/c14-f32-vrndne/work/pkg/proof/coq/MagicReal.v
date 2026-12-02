From Coq Require Import Reals ZArith Lia Lra.
From Flocq.Core Require Import Core.
Open Scope R_scope.
Local Instance precision24_positive : Prec_gt_0 24.
Proof. unfold Prec_gt_0. lia. Qed.

Lemma floor_integer_shift : forall (x : R) (k : Z),
  Zfloor (x + IZR k) = (Zfloor x + k)%Z.
Proof.
  intros x k. apply Zfloor_imp. rewrite !plus_IZR.
  pose proof (Zfloor_lb x). pose proof (Zfloor_ub x). split; lra.
Qed.

Lemma ceil_integer_shift : forall (x : R) (k : Z),
  Zceil (x + IZR k) = (Zceil x + k)%Z.
Proof.
  intros x k. apply Zceil_imp. rewrite minus_IZR, !plus_IZR.
  pose proof (Zceil_lb x). pose proof (Zceil_ub x). split; lra.
Qed.

Lemma nearest_even_integer_shift : forall (x : R) (k : Z),
  Z.even k = true ->
  ZnearestE (x + IZR k) = (ZnearestE x + k)%Z.
Proof.
  intros x k Hk. unfold Znearest.
  rewrite floor_integer_shift, ceil_integer_shift, plus_IZR.
  replace (x + IZR k - (IZR (Zfloor x) + IZR k))
    with (x - IZR (Zfloor x)) by ring.
  rewrite Z.even_add, Hk. simpl.
  destruct (Rcompare (x - IZR (Zfloor x)) (/ 2));
    destruct (Z.even (Zfloor x)); reflexivity.
Qed.

(* Real-number core of the magic addition, excluding the upper endpoint.
   This is not yet a refinement of the binary32 lane functions. *)
Theorem magic_add_real : forall x : R,
  0 <= x < 8388608 ->
  round radix2 (FLT_exp (-149) 24) ZnearestE (x + 8388608) - 8388608
    = IZR (ZnearestE x).
Proof.
  intros x Hx.
  assert (Hm : (mag radix2 (x + 8388608) : Z) = 24%Z).
  { apply mag_unique_pos. change (8388608 <= x + 8388608 < 16777216). lra. }
  assert (He : cexp radix2 (FLT_exp (-149) 24) (x + 8388608) = 0%Z).
  { unfold cexp. rewrite Hm. reflexivity. }
  unfold round, scaled_mantissa. rewrite He.
  change (IZR (ZnearestE ((x + 8388608) * 1)) * 1 - 8388608 = IZR (ZnearestE x)).
  rewrite Rmult_1_r, Rmult_1_r.
  replace 8388608 with (IZR 8388608) by reflexivity.
  rewrite nearest_even_integer_shift by reflexivity.
  rewrite plus_IZR. ring.
Qed.

Print Assumptions magic_add_real.

Lemma binary32_small_integer_format : forall z : Z,
  (Z.abs z < 16777216)%Z ->
  generic_format radix2 (FLT_exp (-149) 24) (IZR z).
Proof.
  intros z Hz. apply generic_format_FLT.
  apply (FLT_spec radix2 (-149) 24 (IZR z) (Float radix2 z 0)).
  - change (IZR z = IZR z * 1). ring.
  - exact Hz.
  - simpl. lia.
Qed.

Lemma nearest_even_magic_range : forall x : R, 0 <= x <= 8388608 ->
  (0 <= ZnearestE x <= 8388608)%Z.
Proof.
  intros x Hx.
  pose proof (Zrnd_le ZnearestE 0 x (proj1 Hx)) as Hl.
  pose proof (Zrnd_le ZnearestE x (IZR 8388608) (proj2 Hx)) as Hu.
  rewrite (Zrnd_IZR ZnearestE 0) in Hl.
  rewrite (Zrnd_IZR ZnearestE 8388608) in Hu. lia.
Qed.

Lemma magic_add_real_closed : forall x : R, 0 <= x <= 8388608 ->
  round radix2 (FLT_exp (-149) 24) ZnearestE (x + 8388608) - 8388608
  = IZR (ZnearestE x).
Proof.
  intros x Hx. destruct (Req_dec x 8388608) as [-> | Hne].
  - replace (8388608 + 8388608) with (bpow radix2 24)
      by (change (16777216 = 8388608 + 8388608); ring).
    rewrite (round_generic radix2 (FLT_exp (-149) 24) ZnearestE).
    + replace 8388608 with (IZR 8388608) by reflexivity.
      rewrite (Zrnd_IZR ZnearestE 8388608).
      change (16777216 - 8388608 = 8388608). ring.
    + apply (generic_format_FLT_bpow radix2 (-149) 24 24). lia.
  - apply magic_add_real. lra.
Qed.

Theorem magic_add_sub_real : forall x : R,
  0 <= x <= 8388608 ->
  round radix2 (FLT_exp (-149) 24) ZnearestE
    (round radix2 (FLT_exp (-149) 24) ZnearestE (x + 8388608) - 8388608)
    = IZR (ZnearestE x).
Proof.
  intros x Hx.
  pose proof (nearest_even_magic_range x Hx) as Hz.
  pose proof (magic_add_real_closed x Hx) as Hsum.
  rewrite Hsum.
  apply (round_generic radix2 (FLT_exp (-149) 24) ZnearestE).
  apply binary32_small_integer_format.
  rewrite Z.abs_eq by lia. lia.
Qed.

Print Assumptions magic_add_sub_real.
