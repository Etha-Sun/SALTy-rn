From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Lemma weight_pair_advance : forall bw b K d total todo,
 total-todo=4*d ->
 bw+32*(b*(K+1)+1+(d+1))+4*4+4*4=
 bw+32*(K+1)*b+32+8*(total-(todo-2*4)).
Proof. intros. nia. Qed.
Set Printing All.
Print Assumptions weight_pair_advance.
