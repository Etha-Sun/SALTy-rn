(* Pure control/progress consequences of the existing contracts. *)
From Coq Require Import ZArith List Bool Lia.
Require Coq.Logic.FunctionalExtensionality.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Join Require Import JoinModel.
From C04Width Require Import WidthModel.
From C04Loop Require Import RowLoop.
Local Open Scope Z_scope.
Lemma written_no_channels : forall output hs cs start finish ow p,
 written output hs cs 0 start finish ow p=false.
Proof.
 intros; unfold written.
 destruct (Z.leb_spec 0 ((p-output)/cs));
 destruct (Z.ltb_spec ((p-output)/cs) 0); try lia;
 repeat rewrite Bool.andb_false_r; reflexivity.
Qed.
Lemma final_no_channels : forall pixel O output hs cs start finish ow,
 final_state pixel O output hs cs 0 start finish ow=O.
Proof.
 intros; apply FunctionalExtensionality.functional_extensionality; intro p; unfold final_state.
 destruct (Z.leb_spec 0 ((p-output)/cs));
 destruct (Z.ltb_spec ((p-output)/cs) 0); try lia;
 repeat rewrite Bool.andb_false_r; reflexivity.
Qed.
Lemma progress_final : forall F O OC input zero weights output h n top cn hs cs start finish lo hi,
 0<=cn ->
 c04_progress F O OC input zero weights output h n top cn hs cs start finish finish 0 lo hi ->
 state_related OC (named_A F O input zero weights output h n top cn hs cs start finish (bits32 lo) (bits32 hi)).
Proof.
 intros; unfold c04_progress in H0.
 rewrite Z.min_l in H0 by lia.
 rewrite final_no_channels in H0; exact H0.
Qed.
Lemma prefix_final : forall O OC output hs cs cn start finish ow,
 0<=cn -> prefix_frame O OC output hs cs cn start finish finish 0 ow ->
 unwritten_frame O OC output hs cs cn start finish ow.
Proof.
 unfold prefix_frame,unwritten_frame; intros O OC output hs cs cn start finish ow Hc H p Hp.
 apply H. rewrite Z.min_l by lia. rewrite written_no_channels, Bool.orb_false_r. exact Hp.
Qed.
Print Assumptions written_no_channels.
Print Assumptions final_no_channels.
Print Assumptions progress_final.
Print Assumptions prefix_final.
