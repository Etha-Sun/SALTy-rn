From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma entry_depth_range : forall e k p q off,
 0<=e ->0<=k ->0<p<=e ->0<=q ->0<=off ->q+off<k ->
 0<1+(e-p)*k+q+off<=e*k.
Proof. intros. nia. Qed.
Print Assumptions entry_depth_range.
