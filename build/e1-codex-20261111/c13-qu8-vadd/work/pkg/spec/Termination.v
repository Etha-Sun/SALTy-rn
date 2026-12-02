(* Numeric ranks used by the two source loops. QCP itself checks partial
   correctness; these lemmas are not a separate operational C semantics. *)
From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma neon_batch_decreases : forall n, 8<=n -> 0<=n-8<n.
Proof. intros; lia. Qed.
Lemma rvv_batch_decreases : forall n vl, 1<=vl<=n -> 0<=n-vl<n.
Proof. intros; lia. Qed.
Print Assumptions neon_batch_decreases.
Print Assumptions rvv_batch_decreases.
