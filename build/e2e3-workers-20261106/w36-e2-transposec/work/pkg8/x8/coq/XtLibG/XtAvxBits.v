(* Bit / round_down facts of the AVX unit (tail counter 0 <= bh < 4; `Z.rem`, `Z.quot` are what the generated VCs use for % and /). *)
From Coq Require Import ZArith Lia.
From XtLib Require Import XtX86 XtX86Col4.
Local Open Scope Z_scope.

Lemma xt_rd_land4 : forall n q, (q - 2) * (q - 4) = 0 -> 2 <= q -> q <= 4 -> Z.land n (- q) = xt_rd n q.
Proof.
  intros n q H H1 H2. unfold xt_rd.
  assert (q = 2 \/ q = 4) as [-> | ->] by nia.
  - exact (xt_land_neg_pow n 1 ltac:(lia)).
  - exact (xt_land_neg_pow n 2 ltac:(lia)).
Qed.

Lemma xt_bits4 : forall bh, 0 <= bh -> bh < 4 ->
  bh = 2 * Z.quot bh 2 + Z.rem bh 2 /\ 0 <= Z.quot bh 2 <= 1 /\ 0 <= Z.rem bh 2 <= 1 /\
  Z.land bh 2 = 2 * Z.quot bh 2 /\ Z.land bh 1 = Z.rem bh 2.
Proof.
  intros bh H0 H1.
  assert (bh = 0 \/ bh = 1 \/ bh = 2 \/ bh = 3) as Hc by lia.
  destruct Hc as [-> | [-> | [-> | ->]]]; vm_compute; repeat split; try discriminate; try reflexivity.
Qed.

Lemma xt_rd4_bh : forall BH bh, 0 <= bh -> bh < 4 -> bh <= BH -> Z.rem (BH - bh) 4 = 0 -> xt_rd BH 4 = BH - bh.
Proof.
  intros BH bh H0 H1 H2 H3. unfold xt_rd. rewrite Z.rem_mod_nonneg in H3 by lia.
  pose proof (Z.div_mod (BH - bh) 4 ltac:(lia)) as D.
  remember ((BH - bh) / 4) as q.
  assert (E : BH = bh + q * 4) by lia.
  assert (M : BH mod 4 = bh).
  { rewrite E. rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  lia.
Qed.

Lemma xt_rd2_bh4 : forall BH bh, 0 <= bh -> bh < 4 -> bh <= BH -> Z.rem (BH - bh) 4 = 0 -> xt_rd BH 2 = BH - Z.rem bh 2.
Proof.
  intros BH bh H0 H1 H2 H3. unfold xt_rd. rewrite Z.rem_mod_nonneg in H3 by lia. rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.div_mod (BH - bh) 4 ltac:(lia)) as D.
  remember ((BH - bh) / 4) as q.
  assert (E : BH = bh + (2 * q) * 2) by lia.
  assert (M : BH mod 2 = bh mod 2).
  { rewrite E. rewrite Z.mod_add by lia. reflexivity. }
  lia.
Qed.
