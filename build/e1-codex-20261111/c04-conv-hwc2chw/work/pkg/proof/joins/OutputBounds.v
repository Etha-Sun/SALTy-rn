From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma width_two_bound : forall n, 4<=n -> 2<=Z.quot (n+1) 2.
Proof. intros; rewrite Z.quot_div_nonneg by lia. apply Z.div_le_lower_bound; lia. Qed.
Lemma width_two_alternative : forall n, n<4 \/ 2<=Z.quot (n+1) 2.
Proof. intros; destruct (Z_lt_ge_dec n 4); [left;assumption|right;apply width_two_bound;lia]. Qed.
Print Assumptions width_two_bound.
Print Assumptions width_two_alternative.
