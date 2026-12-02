(* Every row selected by the existing named model is readable under the
   original domain. No additional premise and no intrinsic contract changes. *)
From Coq Require Import ZArith Lia Bool.
From C04Spec Require Import Model Memory.
Local Open Scope Z_scope.
Lemma domain_row_window : forall F input zero weights params H N top start finish channels row,
 input_domain F input zero weights params H N top start finish channels ->
 window F (row_base input zero H N row) (3*N+3).
Proof.
 intros F input zero weights params H N top start finish channels row Hd.
 assert (Hwi:window F input (3*H*N+3)) by (unfold input_domain in Hd; tauto).
 assert (Hwz:window F zero (3*N+3)) by (unfold input_domain in Hd; tauto).
 assert (HN:0<N) by (unfold input_domain in Hd; tauto).
 unfold row_base. destruct ((row <? 0) || (H <=? row)) eqn:E; [exact Hwz|].
 apply orb_false_iff in E. destruct E as [El Eh].
 apply Z.ltb_ge in El. apply Z.leb_gt in Eh.
 eapply window_sub; [exact Hwi|lia|nia| |].
 - replace (input+12*row*N-input) with ((3*row*N)*4) by ring.
   apply Z.mod_mul. lia.
 - replace (input+12*row*N-input) with ((3*row*N)*4) by ring.
   rewrite Z.div_mul by lia. nia.
Qed.
Print Assumptions domain_row_window.
