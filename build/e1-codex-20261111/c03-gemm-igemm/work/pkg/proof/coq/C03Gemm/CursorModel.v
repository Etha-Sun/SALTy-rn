(* Exit cursor values are unobserved. Active iterations expose exact cursors,
   as in the reused FullModel.outer_cursor_state, with general byte strides. *)
From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
Definition cursor_state (n k bw ab0 ab1 ab2 ab3 cb0 cb1 cb2 cb3 nc w a0 a1 a2 a3 c0 c1 c2 c3:Z) : Prop :=
 nc=0 \/ (0<nc /\ (n-nc) mod 8=0 /\
 w=bw+32*(k+1)*((n-nc)/8) /\
 a0=ab0 /\ a1=ab1 /\ a2=ab2 /\ a3=ab3 /\
 c0=cb0+4*(n-nc) /\ c1=cb1+4*(n-nc) /\ c2=cb2+4*(n-nc) /\ c3=cb3+4*(n-nc)).
Lemma cursor_done : forall n k bw ab0 ab1 ab2 ab3 cb0 cb1 cb2 cb3 nc w a0 a1 a2 a3 c0 c1 c2 c3,
 nc=0 -> cursor_state n k bw ab0 ab1 ab2 ab3 cb0 cb1 cb2 cb3 nc w a0 a1 a2 a3 c0 c1 c2 c3.
Proof. intros;left;assumption. Qed.
Lemma cursor_active : forall n k bw ab0 ab1 ab2 ab3 cb0 cb1 cb2 cb3 nc w a0 a1 a2 a3 c0 c1 c2 c3,
 cursor_state n k bw ab0 ab1 ab2 ab3 cb0 cb1 cb2 cb3 nc w a0 a1 a2 a3 c0 c1 c2 c3 -> 0<nc ->
 (n-nc) mod 8=0 /\ w=bw+32*(k+1)*((n-nc)/8) /\
 a0=ab0 /\ a1=ab1 /\ a2=ab2 /\ a3=ab3 /\
 c0=cb0+4*(n-nc) /\ c1=cb1+4*(n-nc) /\ c2=cb2+4*(n-nc) /\ c3=cb3+4*(n-nc).
Proof. unfold cursor_state;intros. destruct H as [E|[_ H]];[lia|assumption]. Qed.
Set Printing All.
Print Assumptions cursor_done.
Print Assumptions cursor_active.
