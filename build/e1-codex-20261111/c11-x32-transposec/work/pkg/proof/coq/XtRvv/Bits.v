From Coq Require Import ZArith Lia.
Open Scope Z_scope.

Lemma xt_land_mod4 : forall x, 0 <= x -> Z.land x 3 = x mod 4.
Proof.
  intros x Hx.
  replace 3 with (Z.ones 2) by reflexivity.
  rewrite Z.land_ones by lia.
  reflexivity.
Qed.

Lemma xt_land2 : forall x, 0 <= x -> Z.land x 2 = x mod 4 / 2 * 2.
Proof.
  intros x Hx.
  replace 2 with (Z.land 3 2) at 1 by reflexivity.
  rewrite Z.land_assoc, xt_land_mod4 by lia.
  assert (H : x mod 4 = 0 \/ x mod 4 = 1 \/ x mod 4 = 2 \/ x mod 4 = 3) by (pose proof (Z.mod_pos_bound x 4 ltac:(lia)); lia).
  destruct H as [H | [H | [H | H]]]; rewrite H; reflexivity.
Qed.

Lemma xt_land1 : forall x, 0 <= x -> Z.land x 1 = x mod 2.
Proof.
  intros x Hx.
  replace 1 with (Z.ones 1) by reflexivity.
  rewrite Z.land_ones by lia.
  reflexivity.
Qed.
