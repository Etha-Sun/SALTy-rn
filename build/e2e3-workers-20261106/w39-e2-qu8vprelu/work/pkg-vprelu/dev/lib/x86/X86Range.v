(* X86Range: range lemmas for the bitwise lane operations (used by the cross-check files). *)
From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.

Lemma range_from_shiftr : forall x, 0 <= x -> Z.shiftr x 32 = 0 -> x < 4294967296.
Proof.
  intros x Hx H.
  assert (H2 : x / 4294967296 = 0) by (rewrite <- H, Z.shiftr_div_pow2; [reflexivity | lia]).
  pose proof (Z.div_mod x 4294967296 ltac:(lia)) as H3.
  pose proof (Z.mod_pos_bound x 4294967296 ltac:(lia)) as H4.
  rewrite H2 in H3. lia.
Qed.

Lemma shiftr32_small : forall a, 0 <= a < 4294967296 -> Z.shiftr a 32 = 0.
Proof.
  intros a H. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 32) with 4294967296.
  apply Z.div_small; lia.
Qed.

Lemma lor_range : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= Z.lor a b < 4294967296.
Proof.
  intros a b Ha Hb. assert (0 <= Z.lor a b) by (apply Z.lor_nonneg; lia). split; [exact H|].
  apply range_from_shiftr; [exact H|]. rewrite Z.shiftr_lor, (shiftr32_small a Ha), (shiftr32_small b Hb). reflexivity.
Qed.

Lemma land_range : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= Z.land a b < 4294967296.
Proof.
  intros a b Ha Hb. assert (0 <= Z.land a b) by (apply Z.land_nonneg; lia). split; [exact H|].
  apply range_from_shiftr; [exact H|]. rewrite Z.shiftr_land, (shiftr32_small a Ha), (shiftr32_small b Hb). reflexivity.
Qed.

Lemma lxor_range : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= Z.lxor a b < 4294967296.
Proof.
  intros a b Ha Hb. assert (0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia). split; [exact H|].
  apply range_from_shiftr; [exact H|]. rewrite Z.shiftr_lxor, (shiftr32_small a Ha), (shiftr32_small b Hb). reflexivity.
Qed.

Lemma andnot_range : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= Z.land (Z.lnot a) b < 4294967296.
Proof.
  intros a b Ha Hb. assert (0 <= Z.land (Z.lnot a) b) by (apply Z.land_nonneg; lia). split; [exact H|].
  apply range_from_shiftr; [exact H|]. rewrite Z.shiftr_land, (shiftr32_small b Hb). rewrite Z.land_0_r. reflexivity.
Qed.
