From Coq Require Import ZArith Bool List Lia.
From MaxPool Require Export InputDomain.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Fixpoint mp_fpop (F:MPFloatMap) (p:Z) : MPFloatMap :=
  match F with []=>[] | (q,v)::rest =>
    if Z.eqb p q then rest else (q,v)::mp_fpop rest p end.

(* Same proved map-pop construction as the old pointer-table view, now
   for Float cells. Neither this lemma nor its callers define an intrinsic. *)
Lemma mp_data_pop : forall F p, mp_present F p ->
  mp_data F --||-- (p # Float |-> mp_get F p) ** mp_data (mp_fpop F p).
Proof.
  induction F as [|[q v]F IH]; intros p H.
  - unfold mp_present in H; contradiction.
  - unfold mp_present in H; cbn [mp_get] in H.
    cbn [mp_data mp_fpop mp_get].
    destruct (Z.eqb_spec p q) as [Heq|Hneq].
    + subst p; split; entailer!.
    + assert (Hin:mp_present F p).
      { unfold mp_present. destruct H as [Heq|Hin]; [inversion Heq; congruence|exact Hin]. }
      specialize (IH p Hin); destruct IH as [Hforward Hback].
      cbn [mp_data]. split.
      * sep_apply Hforward; entailer!.
      * sep_apply Hback; entailer!.
Qed.

Print Assumptions mp_data_pop.
