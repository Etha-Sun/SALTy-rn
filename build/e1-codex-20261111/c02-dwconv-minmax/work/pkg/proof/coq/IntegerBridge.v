From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
(* QCP's C remainder is Z.rem, whereas packed4 indexing uses Euclidean mod. *)
Lemma dw_rem4_to_mod : forall x,Z.rem x 4=0 ->x mod 4=0.
Proof.
 intros x H. pose proof(Z.quot_rem x 4 ltac:(lia)).
 pose proof(Z.div_mod x 4 ltac:(lia)). pose proof(Z.mod_pos_bound x 4 ltac:(lia)). lia.
Qed.
Print Assumptions dw_rem4_to_mod.
Lemma dw_rem4_succ : forall x,Z.rem x 4=0 ->Z.rem(x+4)4=0.
Proof.
 intros x H. pose proof(Z.quot_rem x 4 ltac:(lia)).
 replace(x+4)with((Z.quot x 4+1)*4)by lia.
 apply Z.rem_mul;lia.
Qed.
