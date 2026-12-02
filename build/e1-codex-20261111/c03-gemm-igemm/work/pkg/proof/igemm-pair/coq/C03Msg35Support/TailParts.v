From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma bit_two_mod n: Z.land n 2=Z.land(n mod 4)2.
Proof.
 replace(n mod 4)with(Z.land n(Z.ones 2))by(rewrite Z.land_ones by lia;reflexivity).
 rewrite <-Z.land_assoc;reflexivity.
Qed.
Lemma split_two_set n:
 0<=n ->Z.land n 2<>0 ->2*(n÷2)=4*(n÷4)+2.
Proof.
 intros HN HB;rewrite bit_two_mod in HB.
 pose proof(Z.mod_pos_bound n 4 ltac:(lia));pose proof(Z.div_mod n 4 ltac:(lia)).
 pose proof(Z.mod_pos_bound n 2 ltac:(lia));pose proof(Z.div_mod n 2 ltac:(lia)).
 rewrite !Z.quot_div_nonneg by lia.
 assert(n mod 4=0\/n mod 4=1\/n mod 4=2\/n mod 4=3)by lia.
 destruct H3 as[E|[E|[E|E]]];rewrite E in *;cbn in HB;lia.
Qed.
Lemma split_two_clear n:
 0<=n ->Z.land n 2=0 ->2*(n÷2)=4*(n÷4).
Proof.
 intros HN HB;rewrite bit_two_mod in HB.
 pose proof(Z.mod_pos_bound n 4 ltac:(lia));pose proof(Z.div_mod n 4 ltac:(lia)).
 pose proof(Z.mod_pos_bound n 2 ltac:(lia));pose proof(Z.div_mod n 2 ltac:(lia)).
 rewrite !Z.quot_div_nonneg by lia.
 assert(n mod 4=0\/n mod 4=1\/n mod 4=2\/n mod 4=3)by lia.
 destruct H3 as[E|[E|[E|E]]];rewrite E in *;cbn in HB;lia.
Qed.
Lemma bit_one_mod n:Z.land n 1=n mod 2.
Proof. change 1 with(Z.ones 1);rewrite Z.land_ones by lia;reflexivity. Qed.
Lemma split_one_set n:0<=n ->Z.land n 1<>0 ->2*(n÷2)+1=n.
Proof.
 intros HN HB;rewrite bit_one_mod in HB.
 pose proof(Z.mod_pos_bound n 2 ltac:(lia));pose proof(Z.div_mod n 2 ltac:(lia)).
 rewrite Z.quot_div_nonneg by lia;lia.
Qed.
Lemma split_one_clear n:0<=n ->Z.land n 1=0 ->2*(n÷2)=n.
Proof.
 intros HN HB;rewrite bit_one_mod in HB.
 pose proof(Z.div_mod n 2 ltac:(lia));rewrite Z.quot_div_nonneg by lia;lia.
Qed.
