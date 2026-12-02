(* round_down_po2 of the block height against the tail counter bh (BH - bh is a multiple of 8, 0 <= bh < 8). `Z.rem` is what the generated VCs use for `%`. *)
From Coq Require Import ZArith Lia.
From XtLib Require Import XtX86.
Local Open Scope Z_scope.

Lemma xt_rd8_bh : forall BH bh, 0 <= bh -> bh < 8 -> bh <= BH -> Z.rem (BH - bh) 8 = 0 -> xt_rd BH 8 = BH - bh.
Proof.
  intros BH bh H0 H1 H2 H3. unfold xt_rd. rewrite Z.rem_mod_nonneg in H3 by lia.
  pose proof (Z.div_mod (BH - bh) 8 ltac:(lia)) as D.
  remember ((BH - bh) / 8) as q.
  assert (E : BH = bh + q * 8) by lia.
  assert (M : BH mod 8 = bh).
  { rewrite E. rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  lia.
Qed.

Lemma xt_rd2_bh : forall BH bh, 0 <= bh -> bh < 8 -> bh <= BH -> Z.rem (BH - bh) 8 = 0 -> xt_rd BH 2 = BH - Z.rem bh 2.
Proof.
  intros BH bh H0 H1 H2 H3. unfold xt_rd. rewrite Z.rem_mod_nonneg in H3 by lia. rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.div_mod (BH - bh) 8 ltac:(lia)) as D.
  remember ((BH - bh) / 8) as q.
  assert (E : BH = bh + (4 * q) * 2) by lia.
  assert (M : BH mod 2 = bh mod 2).
  { rewrite E. rewrite Z.mod_add by lia. reflexivity. }
  lia.
Qed.
