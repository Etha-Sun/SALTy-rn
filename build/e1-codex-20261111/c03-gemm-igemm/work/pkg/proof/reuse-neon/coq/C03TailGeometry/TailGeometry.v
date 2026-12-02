From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma depth_tail_C : forall total todo,
 0<=todo ->todo<8 ->todo<>0 ->todo<=total ->Z.rem todo 4=0 ->Z.rem total 4=0 ->
 todo=4 /\ Z.quot(total-todo)4+1=Z.quot total 4.
Proof.
 intros total todo HT H8 HNZ HLE HR HRT.
 pose proof(Z.quot_rem todo 4 ltac:(lia)) as ET;rewrite HR in ET.
 assert(E4:todo=4) by lia. split;[exact E4|].
 subst todo. repeat rewrite Z.quot_div_nonneg by lia.
 replace total with (1*4+(total-4)) at 2 by ring.
 rewrite Z.div_add_l by lia. lia.
Qed.
Lemma weight_tail_advance : forall bw b K d,
 d+1=K ->bw+32*(b*(K+1)+1+d)+4*4+4*4=bw+32*(K+1)*(b+1).
Proof. intros. nia. Qed.
Lemma weight_done_advance : forall bw b K total,
 total=4*K ->bw+32*(K+1)*b+32+8*total=bw+32*(K+1)*(b+1).
Proof. intros. nia. Qed.
Set Printing All.
Print Assumptions depth_tail_C.
Print Assumptions weight_tail_advance.
Print Assumptions weight_done_advance.
