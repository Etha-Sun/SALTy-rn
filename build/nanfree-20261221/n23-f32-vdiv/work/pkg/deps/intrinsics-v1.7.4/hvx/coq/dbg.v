From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma div_mod_exact : forall a d q r, 0 < d -> 0 <= r < d -> a = d * q + r -> a / d = q /\ a mod d = r.
Proof.
  intros a d q r Hd Hr Ha. split.
  - symmetry. apply Z.div_unique_pos with (r := r); lia.
  - symmetry. apply Z.mod_unique_pos with (q := q); lia.
Qed.
Lemma t : forall b0 b1 b2 b3, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) mod 256 = b0.
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3.
  destruct (div_mod_exact (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) 256 (b1 + 256 * b2 + 65536 * b3) b0) as [Q1 R1].
  - lia.
  - lia.
  - lia.
  - Show. exact R1.
Qed.
