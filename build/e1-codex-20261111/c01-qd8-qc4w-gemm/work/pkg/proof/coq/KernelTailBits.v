From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Ltac finite_tail n :=
 assert (Cases:n=0 \/ n=1 \/ n=2 \/ n=3 \/ n=4 \/ n=5 \/ n=6 \/ n=7 \/ n=8 \/ n=9 \/ n=10 \/ n=11 \/ n=12 \/ n=13 \/ n=14 \/ n=15) by lia;
 repeat match goal with H:_\/_ |- _=>destruct H end;subst n;vm_compute;intuition congruence.
Lemma tail_bit8 : forall n,0<=n<16 ->
 (Z.land n 8=0 /\ 0<=n<8) \/ (Z.land n 8=8 /\ 8<=n<16).
Proof. intros n H;finite_tail n. Qed.
Lemma tail_bit4 : forall n,0<=n<16 ->
 (Z.land n 4=0 /\ 0<=n-Z.land n 8<4) \/
 (Z.land n 4=4 /\ 4<=n-Z.land n 8<8).
Proof. intros n H;finite_tail n. Qed.
Lemma tail_bit2 : forall n,0<=n<16 ->
 (Z.land n 2=0 /\ 0<=n-Z.land n 8-Z.land n 4<2) \/
 (Z.land n 2=2 /\ 2<=n-Z.land n 8-Z.land n 4<4).
Proof. intros n H;finite_tail n. Qed.
Lemma tail_bit1 : forall n,0<=n<16 ->
 (Z.land n 1=0 /\ 0<=n-Z.land n 8-Z.land n 4-Z.land n 2<1) \/
 (Z.land n 1=1 /\ 1<=n-Z.land n 8-Z.land n 4-Z.land n 2<2).
Proof. intros n H;finite_tail n. Qed.
Lemma even_tail : forall n,0<=n<8 ->n mod 2=0 ->n=0 \/ n=2 \/ n=4 \/ n=6.
Proof. intros n H HE;pose proof(Z.div_mod n 2 ltac:(lia));lia. Qed.
Print Assumptions tail_bit8.
Print Assumptions tail_bit4.
Print Assumptions tail_bit2.
Print Assumptions tail_bit1.
Print Assumptions even_tail.
