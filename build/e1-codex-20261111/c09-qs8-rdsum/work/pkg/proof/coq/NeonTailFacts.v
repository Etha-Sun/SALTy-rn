From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma neon_tail_bits : forall ch,0<ch<16 -> exists b4 b2 b1,
 0<=b4<=1 /\ 0<=b2<=1 /\ 0<=b1<=1 /\
 Z.land ch 4=4*b4 /\ Z.land ch 2=2*b2 /\ Z.land ch 1=b1 /\
 ((ch<8 /\ ch=4*b4+2*b2+b1) \/ (8<=ch /\ ch=8+4*b4+2*b2+b1)) /\
 (Z.land ch 4=0 \/ (Z.land ch 4=4 /\ 4<=ch)) /\
 (Z.land ch 2=0 \/ (Z.land ch 2=2 /\ 2<=ch-Z.land ch 4)) /\
 (Z.land ch 1=0 \/ (Z.land ch 1=1 /\ 1<=ch-Z.land ch 4-Z.land ch 2)).
Proof.
 intros ch Hch;exists(Z.land ch 4/4),(Z.land ch 2/2),(Z.land ch 1).
 assert(E:ch=1 \/ ch=2 \/ ch=3 \/ ch=4 \/ ch=5 \/ ch=6 \/ ch=7 \/ ch=8 \/ ch=9 \/ ch=10 \/ ch=11 \/ ch=12 \/ ch=13 \/ ch=14 \/ ch=15)by lia.
 repeat match goal with H:_\/_ |- _=>destruct H end;subst ch;vm_compute;intuition congruence.
Qed.
Print Assumptions neon_tail_bits.
