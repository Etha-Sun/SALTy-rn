Require Import C03Msg35Support.SingleFma.
From Coq Require Import ZArith Lia Ring.
Local Open Scope Z_scope.
Lemma single_cursor_step total todo kc k:
 0<=total-todo ->4<=kc ->k=4 ->
 ((total-(todo-8))÷8)*(kc÷4)=
 (total-todo)÷8*(kc÷4)+(kc-k)÷4+1.
Proof.
 intros HT HK ->.
 rewrite(quotient_advance total todo 8 HT ltac:(lia)).
 pose proof(quotient_advance kc 4 4 ltac:(lia)ltac:(lia))as H.
 replace(kc-(4-4))with kc in H by ring.
 rewrite <-Z.add_assoc;rewrite <-H;ring.
Qed.
