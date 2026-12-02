From Coq Require Import ZArith Lia.
From VektoRvv Require Import RvvModel.
From C14 Require Import RvvLane.
Local Open Scope Z_scope.

Lemma magnitude_mod : forall u, rv_and32 u 2147483647 = u mod 2147483648.
Proof.
  intros u. unfold rv_and32.
  change (u32 2147483647) with 2147483647.
  replace 2147483647 with (Z.ones 31) by reflexivity.
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma signed_magnitude : forall u, s32 (u mod 2147483648) = u mod 2147483648.
Proof.
  intro u. pose proof (Z.mod_pos_bound u 2147483648 ltac:(lia)) as H.
  unfold s32. rewrite Z.mod_small by lia.
  assert (Hb : (u mod 2147483648 <? 2147483648) = true) by (apply Z.ltb_lt; lia).
  rewrite Hb. reflexivity.
Qed.

Theorem rnd_mask_threshold : forall u,
  rnd_mask u = if u mod 2147483648 <=? 1258291200 then 1 else 0.
Proof.
  intro u. unfold rnd_mask. rewrite magnitude_mod, signed_magnitude.
  change (s32 1258291200) with 1258291200.
  destruct (u mod 2147483648 <=? 1258291200); reflexivity.
Qed.

Theorem rvv_large_passthrough : forall u,
  1258291200 < u mod 2147483648 -> rnd_rvv_lane u = u.
Proof.
  intros u Hu. unfold rnd_rvv_lane. rewrite rnd_mask_threshold.
  assert (Hb : (u mod 2147483648 <=? 1258291200) = false) by (apply Z.leb_gt; lia).
  rewrite Hb. reflexivity.
Qed.

Theorem rvv_nan_passthrough : forall u,
  isnan32 u = true -> rnd_rvv_lane u = u.
Proof.
  intros u Hu. unfold isnan32 in Hu. apply Z.ltb_lt in Hu.
  apply rvv_large_passthrough. lia.
Qed.

Print Assumptions rnd_mask_threshold.
Print Assumptions rvv_nan_passthrough.
