(* Facts about the small helper functions of the kernels (doz, is_po2, round_down_po2). *)
From Coq Require Import ZArith Lia.
Require Import XtRvv.NeonModel.
Open Scope Z_scope.

Lemma xt_doz_pos : forall a b, b < a -> xt_doz a b = a - b.
Proof. intros a b H. unfold xt_doz. destruct (Z.ltb_spec b a); [reflexivity | lia]. Qed.

Lemma xt_doz_zero : forall a b, a <= b -> xt_doz a b = 0.
Proof. intros a b H. unfold xt_doz. destruct (Z.ltb_spec b a); [lia | reflexivity]. Qed.

Lemma xt_ispo2_no : forall n, n <> 0 -> Z.land n (n - 1) <> 0 -> xt_ispo2 n = 0.
Proof.
  intros n H0 H1. unfold xt_ispo2.
  destruct (Z.eqb_spec n 0); [lia |].
  destruct (Z.eqb_spec (Z.land n (n - 1)) 0); [lia | reflexivity].
Qed.

Lemma xt_ispo2_yes : forall n, n <> 0 -> Z.land n (n - 1) = 0 -> xt_ispo2 n = 1.
Proof.
  intros n H0 H1. unfold xt_ispo2.
  destruct (Z.eqb_spec n 0); [lia |].
  destruct (Z.eqb_spec (Z.land n (n - 1)) 0); [reflexivity | lia].
Qed.

Lemma xt_ispo2_zero : xt_ispo2 0 = 0.
Proof. reflexivity. Qed.

(* Z.land n (-2^k) = n - n mod 2^k *)
Lemma xt_land_neg_pow : forall n k, 0 <= k -> Z.land n (- 2 ^ k) = n - n mod 2 ^ k.
Proof.
  intros n k Hk.
  assert (Hp : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  assert (E : - 2 ^ k = Z.lnot (Z.ones k)).
  { rewrite Z.ones_equiv. unfold Z.lnot. lia. }
  rewrite E, <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  pose proof (Z.div_mod n (2 ^ k) ltac:(lia)).
  lia.
Qed.

Lemma xt_land_neg2 : forall n, Z.land n (-2) = n - n mod 2.
Proof. intros n. exact (xt_land_neg_pow n 1 ltac:(lia)). Qed.

Lemma xt_land_neg4 : forall n, Z.land n (-4) = n - n mod 4.
Proof. intros n. exact (xt_land_neg_pow n 2 ltac:(lia)). Qed.
