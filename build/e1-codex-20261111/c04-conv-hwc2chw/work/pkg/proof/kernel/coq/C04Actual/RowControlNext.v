(* Scalar facts at the next row-loop entry. *)
From Coq Require Import ZArith Lia Ring.
From C04Join Require Import JoinModel.
Local Open Scope Z_scope.
Lemma output1_next : forall output hs y finish,
 y<finish -> c04_output1 output hs y finish+hs=output+hs*Z.min (y+2) finish.
Proof.
 intros; unfold c04_output1; destruct (Z.ltb_spec finish (y+2)).
 - assert (HE:finish=y+1) by lia; rewrite HE;rewrite Z.min_r by lia;ring.
 - rewrite Z.min_l by lia;ring.
Qed.
Lemma row_parity_next : forall y start,
 start<=y -> Z.rem (y-start) 2=0 -> Z.rem (y+2-start) 2=0.
Proof.
 intros; rewrite Z.rem_mod_nonneg in * by lia.
 replace (y+2-start) with ((y-start)+2) by ring.
 rewrite Z.add_mod by lia;rewrite H0;reflexivity.
Qed.
Print Assumptions output1_next.
Print Assumptions row_parity_next.
