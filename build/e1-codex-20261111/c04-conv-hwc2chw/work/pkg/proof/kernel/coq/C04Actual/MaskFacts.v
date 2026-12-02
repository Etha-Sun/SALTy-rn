(* Generic union of adjacent row masks. *)
From Coq Require Import ZArith Bool Lia.
Require Coq.Logic.FunctionalExtensionality.
From C04Spec Require Import Model.
Local Open Scope Z_scope.
Lemma written_row_union : forall output hs cs cn start mid finish ow p,
 start<=mid<=finish ->
 (written output hs cs cn start mid ow p || written output hs cs cn mid finish ow p)=
 written output hs cs cn start finish ow p.
Proof.
 intros; unfold written.
 apply Bool.eq_true_iff_eq.
 repeat rewrite Bool.orb_true_iff.
 repeat rewrite Bool.andb_true_iff.
 repeat rewrite Z.leb_le; repeat rewrite Z.ltb_lt.
 intuition lia.
Qed.
Lemma final_row_union : forall pixel O output hs cs cn start mid finish ow,
 start<=mid<=finish ->
 final_state pixel (final_state pixel O output hs cs cn start mid ow)
 output hs cs cn mid finish ow=
 final_state pixel O output hs cs cn start finish ow.
Proof.
 intros pixel O output hs cs cn start mid finish ow Hbounds.
 apply FunctionalExtensionality.functional_extensionality; intro p.
 unfold final_state.
 fold (written output hs cs cn mid finish ow p).
 fold (written output hs cs cn start mid ow p).
 fold (written output hs cs cn start finish ow p).
 rewrite <- (written_row_union output hs cs cn start mid finish ow p Hbounds).
 destruct (written output hs cs cn start mid ow p), (written output hs cs cn mid finish ow p); reflexivity.
Qed.
Print Assumptions written_row_union.
Print Assumptions final_row_union.
