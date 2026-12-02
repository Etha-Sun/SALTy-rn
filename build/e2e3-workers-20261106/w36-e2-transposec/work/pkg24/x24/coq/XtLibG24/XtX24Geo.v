(* Geometry of the x24 unit: the window of the 16-byte row loads of the last column group. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas.
Local Open Scope Z_scope.

Lemma xt_last24_ge : forall bw, 1 <= bw -> 3 * bw <= xt_last24 bw.
Proof.
  intros bw H. unfold xt_last24.
  pose proof (Z.div_mod (bw - 1) 4 ltac:(lia)). pose proof (Z.mod_pos_bound (bw - 1) 4 ltac:(lia)). lia.
Qed.

Lemma xt_last24_grp : forall g bw, 0 <= g -> 4 * g < bw -> 12 * g + 16 <= xt_last24 bw.
Proof.
  intros g bw H0 H1. unfold xt_last24.
  assert (g <= (bw - 1) / 4) by (apply Z.div_le_lower_bound; lia). lia.
Qed.

Lemma xt_bh3 : forall bh, 0 < bh -> bh < 4 -> bh = 1 \/ bh = 2 \/ bh = 3.
Proof. intros. lia. Qed.
