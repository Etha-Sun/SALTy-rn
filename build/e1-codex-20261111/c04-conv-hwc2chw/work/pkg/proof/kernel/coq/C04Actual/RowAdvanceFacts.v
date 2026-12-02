(* The finished channel range is the next pair of completed rows. *)
From Coq Require Import ZArith Bool Lia.
From C04Spec Require Import Model.
From C04Join Require Import JoinModel.
From C04Width Require Import WidthModel.
From C04Actual Require Import ControlFacts MaskFacts.
Local Open Scope Z_scope.
Lemma progress_next_row : forall F O OC input zero weights output h n top cn hs cs start finish y done lo hi,
 0<=cn -> start<=y<finish -> cn<=done ->
 c04_progress F O OC input zero weights output h n top cn hs cs start finish y done lo hi ->
 c04_progress F O OC input zero weights output h n top cn hs cs start finish (Z.min (y+2) finish) 0 lo hi.
Proof.
 intros F O OC input zero weights output h n top cn hs cs start finish y done lo hi Hcn Hy Hd HP.
 assert (HM:y<=Z.min (y+2) finish) by (apply Z.min_glb;lia).
 unfold c04_progress in *.
 rewrite (Z.min_r done cn) in HP by lia.
 rewrite (Z.min_l 0 cn) by lia.
 rewrite final_no_channels.
 unfold named_A in *.
 rewrite final_row_union in HP by lia.
 exact HP.
Qed.
Lemma prefix_next_row : forall O OC output hs cs cn start finish ow y done,
 0<=cn -> start<=y<finish -> cn<=done ->
 prefix_frame O OC output hs cs cn start finish y done ow ->
 prefix_frame O OC output hs cs cn start finish (Z.min (y+2) finish) 0 ow.
Proof.
 intros O OC output hs cs cn start finish ow y done Hcn Hy Hd HF p Hnone.
 assert (HM:y<=Z.min (y+2) finish) by (apply Z.min_glb;lia).
 apply HF.
 rewrite (Z.min_r done cn) by lia.
 rewrite written_row_union by lia.
 rewrite (Z.min_l 0 cn),written_no_channels,Bool.orb_false_r in Hnone by lia.
 exact Hnone.
Qed.
Print Assumptions progress_next_row.
Print Assumptions prefix_next_row.
