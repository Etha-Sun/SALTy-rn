(* Bit-test arithmetic of the tail dispatch: for 0 <= b <= 7 the three tests b&4, b&2, b&1 determine b. *)
Require Import Coq.ZArith.ZArith Coq.micromega.Psatz.
Local Open Scope Z_scope.

Lemma land7 : forall b, 0 <= b <= 7 -> b = Z.land b 4 + Z.land b 2 + Z.land b 1.
Proof.
  intros b H.
  assert (b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) as Hc by lia.
  destruct Hc as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; subst; reflexivity.
Qed.

Ltac vc_land :=
  try (match goal with Hz : Z.land ?b 4 = _ |- _ =>
         pose proof (land7 b ltac:(lia)) as Hl7;
         repeat match goal with Hy : Z.land b _ = _ |- _ => rewrite Hy in Hl7 end end).
