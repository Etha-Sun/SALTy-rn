From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma offset2_nonzero : forall nc,0<nc<8 ->Z.land nc 2<>0 ->2*Z.quot nc 2=4*Z.quot nc 4+2.
Proof. intros nc HN HB. assert(C:nc=1\/nc=2\/nc=3\/nc=4\/nc=5\/nc=6\/nc=7) by lia;destruct C as [C|[C|[C|[C|[C|[C|C]]]]]];subst nc;vm_compute in HB;try congruence;reflexivity. Qed.
Lemma offset2_zero : forall nc,0<nc<8 ->Z.land nc 2=0 ->2*Z.quot nc 2=4*Z.quot nc 4.
Proof. intros nc HN HB. assert(C:nc=1\/nc=2\/nc=3\/nc=4\/nc=5\/nc=6\/nc=7) by lia;destruct C as [C|[C|[C|[C|[C|[C|C]]]]]];subst nc;vm_compute in HB;try congruence;reflexivity. Qed.
Lemma offset1_nonzero : forall nc,0<nc<8 ->Z.land nc 1<>0 ->2*Z.quot nc 2=nc-1.
Proof. intros nc HN HB. assert(C:nc=1\/nc=2\/nc=3\/nc=4\/nc=5\/nc=6\/nc=7) by lia;destruct C as [C|[C|[C|[C|[C|[C|C]]]]]];subst nc;vm_compute in HB;try congruence;reflexivity. Qed.
Lemma offset1_zero : forall nc,0<nc<8 ->Z.land nc 1=0 ->2*Z.quot nc 2=nc.
Proof. intros nc HN HB. assert(C:nc=1\/nc=2\/nc=3\/nc=4\/nc=5\/nc=6\/nc=7) by lia;destruct C as [C|[C|[C|[C|[C|[C|C]]]]]];subst nc;vm_compute in HB;try congruence;reflexivity. Qed.
Set Printing All.
Print Assumptions offset2_nonzero.
Print Assumptions offset2_zero.
Print Assumptions offset1_nonzero.
Print Assumptions offset1_zero.
