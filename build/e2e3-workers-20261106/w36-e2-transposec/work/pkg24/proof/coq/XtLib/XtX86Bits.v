(* The row counter 0 <= bh < 8 of the tail: its three bits as the generated VCs see them (QCP: / is Z.quot, % is Z.rem, & is Z.land). *)
From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.

Lemma xt_bits : forall bh, 0 <= bh -> bh < 8 ->
  bh = 4 * Z.quot bh 4 + 2 * Z.rem (Z.quot bh 2) 2 + Z.rem bh 2 /\
  0 <= Z.quot bh 4 <= 1 /\ 0 <= Z.rem (Z.quot bh 2) 2 <= 1 /\ 0 <= Z.rem bh 2 <= 1 /\
  Z.rem bh 4 = 2 * Z.rem (Z.quot bh 2) 2 + Z.rem bh 2 /\
  Z.land bh 4 = 4 * Z.quot bh 4 /\ Z.land bh 2 = 2 * Z.rem (Z.quot bh 2) 2 /\ Z.land bh 1 = Z.rem bh 2.
Proof.
  intros bh H0 H1.
  assert (bh = 0 \/ bh = 1 \/ bh = 2 \/ bh = 3 \/ bh = 4 \/ bh = 5 \/ bh = 6 \/ bh = 7) as Hc by lia.
  destruct Hc as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]; vm_compute; repeat split; try discriminate; try reflexivity.
Qed.
