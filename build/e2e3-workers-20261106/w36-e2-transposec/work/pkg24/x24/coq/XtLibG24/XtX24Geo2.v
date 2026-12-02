(* Geometry of the output windows of the x24 unit. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtX86.
From XtLibG24 Require Import XtX24Geo.
From CommonLib Require Import CommonLib.
Local Open Scope Z_scope.

Lemma xt_al_mul24 : forall c w os, xt_al c w os = xt_al c w 1 * os.
Proof. intros. unfold xt_al. destruct (c <? w); ring. Qed.

(* the window of the store of column c (aliased to column 0 when c >= w) lies inside the output *)
Lemma xt24_al_bound : forall g w c BW OS, 0 <= g -> 4 * g < BW -> w = BW - 4 * g -> 0 <= c < 4 -> 0 <= OS ->
  0 <= 4 * g * OS + xt_al c w OS /\ 4 * g * OS + xt_al c w OS <= (BW - 1) * OS.
Proof.
  intros g w c BW OS Hg Hb Hw Hc HOS.
  rewrite xt_al_mul24.
  assert (Hm : 0 <= 4 * g + xt_al c w 1 <= BW - 1) by (unfold xt_al; destruct (c <? w) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia).
  assert (E3 : 4 * g * OS + xt_al c w 1 * OS = (4 * g + xt_al c w 1) * OS) by ring.
  rewrite E3. split; nia.
Qed.

(* window bounds of the four column slots, for every hypothesis w = BW - 4 * G (consumed: replaced by w + 4 * G = BW): needs 4 * G < BW *)
Ltac bdfacts24 :=
  repeat match goal with |- context [xt_nout 3 ?BW ?BH ?OS] =>
  match goal with H : ?w = BW - 4 * ?G |- _ =>
    try (pose proof (xt24_al_bound G w 0 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)));
    try (pose proof (xt24_al_bound G w 1 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)));
    try (pose proof (xt24_al_bound G w 2 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)));
    try (pose proof (xt24_al_bound G w 3 BW OS ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)));
    let H2 := fresh "Hw4" in assert (H2 : w + 4 * G = BW) by lia; clear H
  end end.

Lemma xt_rem4_step : forall a, 0 <= a -> Z.rem a 4 = 0 -> Z.rem (a + 4) 4 = 0.
Proof.
  intros a Ha H. rewrite Z.rem_mod_nonneg in * by lia.
  replace (a + 4) with (a + 1 * 4) by lia. rewrite Z.mod_add by lia. exact H.
Qed.

Lemma xt_bh3' : forall bh, 0 <= bh -> bh < 4 -> bh <> 0 -> bh = 1 \/ bh = 2 \/ bh = 3.
Proof. intros. lia. Qed.

Ltac bh3 := first [
  (match goal with H1 : 0 <= ?b, H2 : ?b < 4, H3 : ?b <> 0 |- _ => destruct (xt_bh3' b H1 H2 H3) as [E | [E | E]]; subst b end) |
  (match goal with H1 : 0 < ?b, H2 : ?b < 4 |- _ => destruct (xt_bh3 b H1 H2) as [E | [E | E]]; subst b end) ].

Lemma xt_rd4_bh : forall BH bh, 0 <= bh -> bh < 4 -> bh <= BH -> Z.rem (BH - bh) 4 = 0 -> xt_rd BH 4 = BH - bh.
Proof.
  intros BH bh H0 H1 H2 H. unfold xt_rd. rewrite Z.rem_mod_nonneg in H by lia.
  pose proof (Z.div_mod (BH - bh) 4 ltac:(lia)). pose proof (Z.mod_pos_bound BH 4 ltac:(lia)).
  assert (BH mod 4 = bh).
  { replace BH with (bh + (BH - bh)) at 1 by lia. replace (BH - bh) with (4 * ((BH - bh) / 4)) by lia.
    replace (bh + 4 * ((BH - bh) / 4)) with (bh + ((BH - bh) / 4) * 4) by lia. rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  lia.
Qed.

(* wraps of sums with several wrapped operands (the pointer updates of the outer loop) *)
Lemma xt_ul_addr : forall x y, unsigned_last_nbits (x + unsigned_last_nbits y 64) 64 = unsigned_last_nbits (x + y) 64.
Proof. intros. unfold unsigned_last_nbits. rewrite Z.add_mod_idemp_r by (apply Z.pow_nonzero; lia). reflexivity. Qed.

Lemma xt_ul_cong : forall a b k, a = b + 2 ^ 64 * k -> a mod 2 ^ 64 = b mod 2 ^ 64.
Proof.
  intros a b k H. subst a. replace (b + 2 ^ 64 * k) with (b + k * 2 ^ 64) by ring.
  apply Z.mod_add. apply Z.pow_nonzero; lia.
Qed.

Lemma xt_ul_A1 : forall x y z, unsigned_last_nbits (unsigned_last_nbits x 64 + unsigned_last_nbits y 64 + z) 64 = unsigned_last_nbits (x + y + z) 64.
Proof.
  intros. unfold unsigned_last_nbits. assert (Hn : 2 ^ 64 <> 0) by (apply Z.pow_nonzero; lia).
  apply (xt_ul_cong _ _ (- (x / 2 ^ 64) - (y / 2 ^ 64))). rewrite (Z.mod_eq x (2 ^ 64)) by lia. rewrite (Z.mod_eq y (2 ^ 64)) by lia. ring.
Qed.

Lemma xt_ul_A2 : forall x y z w, unsigned_last_nbits (unsigned_last_nbits x 64 + unsigned_last_nbits y 64 + z + w) 64 = unsigned_last_nbits (x + y + z + w) 64.
Proof.
  intros. unfold unsigned_last_nbits. assert (Hn : 2 ^ 64 <> 0) by (apply Z.pow_nonzero; lia).
  apply (xt_ul_cong _ _ (- (x / 2 ^ 64) - (y / 2 ^ 64))). rewrite (Z.mod_eq x (2 ^ 64)) by lia. rewrite (Z.mod_eq y (2 ^ 64)) by lia. ring.
Qed.

Lemma xt_ul_A3 : forall x y z w v, unsigned_last_nbits (unsigned_last_nbits x 64 + unsigned_last_nbits y 64 + z + w + v) 64 = unsigned_last_nbits (x + y + z + w + v) 64.
Proof.
  intros. unfold unsigned_last_nbits. assert (Hn : 2 ^ 64 <> 0) by (apply Z.pow_nonzero; lia).
  apply (xt_ul_cong _ _ (- (x / 2 ^ 64) - (y / 2 ^ 64))). rewrite (Z.mod_eq x (2 ^ 64)) by lia. rewrite (Z.mod_eq y (2 ^ 64)) by lia. ring.
Qed.

Ltac vc_ulflat := repeat (rewrite xt_ul_addr in * || rewrite xt_ul_A1 in * || rewrite xt_ul_A2 in * || rewrite xt_ul_A3 in *).

(* left-associated sums with one wrapped operand (the outer-loop pointer updates after normalising the association) *)
Lemma xt_ul_B1 : forall a y z, unsigned_last_nbits (a + unsigned_last_nbits y 64 + z) 64 = unsigned_last_nbits (a + y + z) 64.
Proof.
  intros. unfold unsigned_last_nbits. assert (Hn : 2 ^ 64 <> 0) by (apply Z.pow_nonzero; lia).
  apply (xt_ul_cong _ _ (- (y / 2 ^ 64))). rewrite (Z.mod_eq y (2 ^ 64)) by lia. ring.
Qed.

Lemma xt_ul_B2 : forall a y z w, unsigned_last_nbits (a + unsigned_last_nbits y 64 + z + w) 64 = unsigned_last_nbits (a + y + z + w) 64.
Proof.
  intros. unfold unsigned_last_nbits. assert (Hn : 2 ^ 64 <> 0) by (apply Z.pow_nonzero; lia).
  apply (xt_ul_cong _ _ (- (y / 2 ^ 64))). rewrite (Z.mod_eq y (2 ^ 64)) by lia. ring.
Qed.

Lemma xt_ul_B3 : forall a y z w v, unsigned_last_nbits (a + unsigned_last_nbits y 64 + z + w + v) 64 = unsigned_last_nbits (a + y + z + w + v) 64.
Proof.
  intros. unfold unsigned_last_nbits. assert (Hn : 2 ^ 64 <> 0) by (apply Z.pow_nonzero; lia).
  apply (xt_ul_cong _ _ (- (y / 2 ^ 64))). rewrite (Z.mod_eq y (2 ^ 64)) by lia. ring.
Qed.

Ltac vc_ulB := repeat (rewrite xt_ul_B3 || rewrite xt_ul_B2 || rewrite xt_ul_B1 || rewrite xt_ul_addr).
