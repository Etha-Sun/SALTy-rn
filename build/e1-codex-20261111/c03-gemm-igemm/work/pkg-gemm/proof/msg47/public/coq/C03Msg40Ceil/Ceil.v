From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma aligned_ceil8_mod : forall x, 0<=x ->x mod 8=0 ->(x+7)÷8=x÷8.
Proof.
 intros x HX HM;repeat rewrite Z.quot_div_nonneg by lia.
 pose proof(Z.div_mod x 8 ltac:(lia))as ED;rewrite HM in ED.
 remember(x/8)as q;assert(EX:x=q*8)by lia.
 rewrite EX;rewrite Z.div_add_l by lia;change(q+0=q);ring.
Qed.
Print Assumptions aligned_ceil8_mod.
