From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Definition ig_cursor (n k e ba bw bc nc a w c:Z) : Prop :=
 nc=0 \/ (0<nc /\ (n-nc) mod 8=0 /\ a=ba /\
 c=bc+4*(n-nc) /\ w=bw+32*(e*k+1)*((n-nc)/8)).
Lemma ig_cursor_initial : forall n k e ba bw bc,
 0<n ->ig_cursor n k e ba bw bc n ba bw bc.
Proof. intros. unfold ig_cursor. right. replace(n-n) with 0 by ring.
 rewrite Z.mod_0_l,Z.div_0_l by lia. repeat split;lia. Qed.
Lemma ig_cursor_done : forall n k e ba bw bc nc a w c,
 nc=0 ->ig_cursor n k e ba bw bc nc a w c.
Proof. intros. left;assumption. Qed.
Lemma ig_cursor_active : forall n k e ba bw bc nc a w c,
 0<nc ->ig_cursor n k e ba bw bc nc a w c ->
 (n-nc) mod 8=0 /\ a=ba /\ c=bc+4*(n-nc) /\
 w=bw+32*(e*k+1)*((n-nc)/8).
Proof. unfold ig_cursor;intros. destruct H0 as [E|[_ H0]];[lia|assumption]. Qed.
Set Printing All.
Print Assumptions ig_cursor_initial.
Print Assumptions ig_cursor_done.
Print Assumptions ig_cursor_active.
