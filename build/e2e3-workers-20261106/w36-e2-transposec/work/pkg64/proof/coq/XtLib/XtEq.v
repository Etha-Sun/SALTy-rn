(* The two outputs of the equivalence unit are related: xt_result does not depend on the initial output buffer on the written bytes. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas.
From VektoSpec Require Import Observation.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Lemma xt_result_related : forall E IN OLD1 OLD2 bw bh is os, Zlength OLD1 = Zlength OLD2 ->
  outputs_related E bw bh os (xt_result E IN OLD1 bw bh is os) (xt_result E IN OLD2 bw bh is os).
Proof.
  intros E IN OLD1 OLD2 bw bh is os HL. unfold outputs_related, xt_related, xt_result.
  rewrite !Zlength_xt_part. split; [exact HL |].
  intros k Hk Hc.
  rewrite !Znth_xt_part by lia. cbv zeta.
  unfold xt_cell in Hc. apply andb_true_iff in Hc. destruct Hc as [Hj Hi].
  assert (Hd : xt_done 1 bw 0 (xt_j bw os k) (xt_r bw os k / E) = true).
  { unfold xt_done. apply orb_true_iff. left. exact Hj. }
  rewrite Hj, Hi, Hd. reflexivity.
Qed.
