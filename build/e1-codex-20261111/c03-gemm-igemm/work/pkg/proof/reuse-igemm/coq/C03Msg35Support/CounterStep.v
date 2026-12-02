From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma count_min t:0<t ->Z.rem t 8=0 ->8<=t.
Proof. intros;pose proof(Z.quot_rem t 8 ltac:(lia));lia. Qed.
Lemma count_decrement t:8<=t ->Z.rem t 8=0 ->Z.rem(t-8)8=0.
Proof.
 intros HT HR;pose proof(Z.quot_rem t 8 ltac:(lia)).
 replace(t-8)with((t÷8-1)*8)by lia;rewrite Z.rem_mul by lia;reflexivity.
Qed.
Lemma add_sub_cancel x y:(x+y)-y=x.
Proof. lia. Qed.
