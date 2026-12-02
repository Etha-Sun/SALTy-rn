From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma low_bit_two : forall n,
 0<=n -> Z.land n 2<>0 ->0<=4*(n÷4) /\4*(n÷4)+2<=n.
Proof.
 intros n HN HB.
 assert(HL:Z.land n 2=Z.land(n mod 4)2).
 { replace(n mod 4)with(Z.land n(Z.ones 2))by(rewrite Z.land_ones by lia;reflexivity).
   rewrite <- Z.land_assoc;reflexivity. }
 rewrite HL in HB.
 pose proof(Z.mod_pos_bound n 4 ltac:(lia)).
 pose proof(Z.div_mod n 4 ltac:(lia)).
 rewrite Z.quot_div_nonneg by lia.
 assert(n mod 4=0\/n mod 4=1\/n mod 4=2\/n mod 4=3)by lia.
 destruct H1 as[E|[E|[E|E]]];rewrite E in *;cbn in HB;lia.
Qed.
Lemma low_bit_one : forall n,
 0<=n -> Z.land n 1<>0 ->0<=2*(n÷2) /\2*(n÷2)+1<=n.
Proof.
 intros n HN HB.
 assert(HL:Z.land n 1=n mod 2).
 { change 1 with(Z.ones 1);rewrite Z.land_ones by lia;reflexivity. }
 rewrite HL in HB.
 pose proof(Z.mod_pos_bound n 2 ltac:(lia)).
 pose proof(Z.div_mod n 2 ltac:(lia)).
 rewrite Z.quot_div_nonneg by lia;lia.
Qed.
