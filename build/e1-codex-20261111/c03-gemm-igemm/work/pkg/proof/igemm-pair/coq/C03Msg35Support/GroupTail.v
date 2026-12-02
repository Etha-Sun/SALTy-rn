From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma group_segment_bounds : forall n c depth t,
 0<c<=n ->0<=depth ->0<=t<=depth ->
 0<=(n-c)÷8*(depth+1)+t<(n+7)÷8*(depth+1).
Proof.
 intros n c depth t HC HD HT.
 rewrite (Z.quot_div_nonneg(n-c)8),(Z.quot_div_nonneg(n+7)8)by lia.
 pose proof(Z.div_mod(n-c)8 ltac:(lia));pose proof(Z.mod_pos_bound(n-c)8 ltac:(lia)).
 pose proof(Z.div_mod(n+7)8 ltac:(lia));pose proof(Z.mod_pos_bound(n+7)8 ltac:(lia)).
 assert(0<=(n-c)/8<(n+7)/8)by lia;nia.
Qed.
Lemma tail_two : forall n,
 0<=n<8 ->Z.land n 2<>0 ->0<=4*(n÷4) /\4*(n÷4)+2<=n.
Proof.
 intros n HN HB.
 assert(n=0\/n=1\/n=2\/n=3\/n=4\/n=5\/n=6\/n=7)by lia.
 repeat match goal with H:_\/_|-_=>destruct H end;
 subst n;vm_compute in *;intuition congruence.
Qed.
Lemma tail_one : forall n,
 0<=n<8 ->Z.land n 1<>0 ->0<=2*(n÷2) /\2*(n÷2)+1<=n.
Proof.
 intros n HN HB.
 assert(n=0\/n=1\/n=2\/n=3\/n=4\/n=5\/n=6\/n=7)by lia.
 repeat match goal with H:_\/_|-_=>destruct H end;
 subst n;vm_compute in *;intuition congruence.
Qed.
