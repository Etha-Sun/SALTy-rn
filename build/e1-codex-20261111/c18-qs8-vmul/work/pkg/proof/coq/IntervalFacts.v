From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Definition qs8_disjoint_intervals a na b nb :=na=0 \/nb=0 \/a+na<=b \/b+nb<=a.
Lemma qs8_prefix_tail_disjoint : forall p n k w,0<=k<=n ->0<w ->
 qs8_disjoint_intervals p(k*w)(p+k*w)((n-k)*w).
Proof. intros;unfold qs8_disjoint_intervals;lia. Qed.
Lemma qs8_adjacent_stores_disjoint : forall p n m,0<=n ->0<=m ->
 qs8_disjoint_intervals p n(p+n)m.
Proof. intros;unfold qs8_disjoint_intervals;lia. Qed.
Lemma qs8_three_tail_stores : forall p n a b c,0<=a ->0<=b ->0<=c ->a+b+c<=n ->
 qs8_disjoint_intervals p a(p+a)b /\
 qs8_disjoint_intervals p a(p+a+b)c /\
 qs8_disjoint_intervals(p+a)b(p+a+b)c.
Proof. intros;unfold qs8_disjoint_intervals;repeat split;lia. Qed.
Print Assumptions qs8_prefix_tail_disjoint.
Print Assumptions qs8_three_tail_stores.
