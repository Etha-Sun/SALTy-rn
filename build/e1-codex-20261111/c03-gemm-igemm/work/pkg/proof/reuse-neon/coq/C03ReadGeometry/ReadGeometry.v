From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
(* Small arithmetic proofs avoid sending unrelated packed-address products to
   the arithmetic solver in an entire generated VC context. *)
Lemma read_delta_geometry : forall base total todo width,
 0<=todo ->todo<=total ->total mod 4=0 ->todo mod 4=0 ->4*width<=todo ->
 0<=(base+total-todo-base)/4 /\
 (base+total-todo-base)/4+width<=total/4 /\
 base+total-todo=base+(base+total-todo-base)/4*4.
Proof.
 intros base total todo width Hr Hrt Ht Hrem Hw.
 replace (base+total-todo-base) with (total-todo) by ring.
 assert (HD:(total-todo) mod 4=0) by (rewrite Zminus_mod,Ht,Hrem;reflexivity).
 pose proof(Z.div_mod total 4 ltac:(lia)) as ET.
 pose proof(Z.div_mod (total-todo) 4 ltac:(lia)) as ED.
 rewrite Ht in ET. rewrite HD in ED. repeat split;lia.
Qed.
Lemma positive_multiple_four : forall n,
 0<=n ->n<>0 ->n mod 4=0 ->4<=n.
Proof.
 intros n Hn Hnz Hr. pose proof(Z.div_mod n 4 ltac:(lia)) as E.
 rewrite Hr in E. lia.
Qed.
Set Printing All.
Print Assumptions read_delta_geometry.
Print Assumptions positive_multiple_four.
