(* Use the exact unwritten frame to advance a completed channel tile. *)
From Coq Require Import ZArith Bool Lia.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Join Require Import JoinModel.
From C04Width Require Import WidthModel.
From C04Tile Require Import ChannelFinalMask.
Local Open Scope Z_scope.
Lemma progress_channel_complete_general : forall F O O0 OC input zero weights output h n top cn hs cs start finish y block k lo hi,
 0<k -> 4*block<cn -> 2*k=4*((n+1)/2) ->
 c04_progress F O O0 input zero weights output h n top cn hs cs start finish y (4*block) lo hi ->
 width_progress F O0 OC input zero weights output h n top cn hs cs finish y block k (bits32 lo) (bits32 hi) ->
 c04_progress F O OC input zero weights output h n top cn hs cs start finish y (4*(block+1)) lo hi.
Proof.
 intros F O O0 OC input zero weights output h n top cn hs cs start finish y block k lo hi Hn Hb Hsize HP HW.
 destruct HW as [[HN HE]|[HN [HS HF]]]; [lia|].
 unfold c04_progress in HP |- *.
 unfold state_related in HP,HS |- *; intro p; specialize (HP p);specialize (HS p).
 unfold width_state in HS.
 unfold final_state in HP |- *.
 fold (written output hs cs (Z.min (4*block) cn) y (Z.min (y+2) finish) ((n+1)/2) p) in HP.
 fold (written output hs cs (Z.min (4*(block+1)) cn) y (Z.min (y+2) finish) ((n+1)/2) p).
 pose proof (width_mask_complete_general output hs cs cn y finish n k block p Hb Hsize) as HM.
 destruct (width_written output hs cs cn finish y block k p) eqn:HR.
 - try rewrite HR in HS;try rewrite HR in HM;rewrite Bool.orb_true_r in HM.
   rewrite <- HM; exact HS.
 - specialize (HF p HR);rewrite HF.
   try rewrite HR in HM;rewrite Bool.orb_false_r in HM.
   rewrite <- HM; exact HP.
Qed.
Lemma prefix_channel_complete_general : forall F O O0 OC input zero weights output h n top cn hs cs start finish y block k lo hi,
 0<k -> 4*block<cn -> 2*k=4*((n+1)/2) ->
 prefix_frame O O0 output hs cs cn start finish y (4*block) ((n+1)/2) ->
 width_progress F O0 OC input zero weights output h n top cn hs cs finish y block k lo hi ->
 prefix_frame O OC output hs cs cn start finish y (4*(block+1)) ((n+1)/2).
Proof.
 intros F O O0 OC input zero weights output h n top cn hs cs start finish y block k lo hi Hn Hb Hsize HP HW.
 destruct HW as [[HN HE]|[HN [HS HF]]]; [lia|].
 intros p Hnone.
 pose proof (width_mask_complete_general output hs cs cn y finish n k block p Hb Hsize) as HM.
 rewrite <- HM in Hnone.
 apply Bool.orb_false_iff in Hnone; destruct Hnone as [Hpast Hrest].
 apply Bool.orb_false_iff in Hrest; destruct Hrest as [Hold HR].
 rewrite (HF p HR); apply HP;rewrite Hpast,Hold;reflexivity.
Qed.
Print Assumptions progress_channel_complete_general.
Print Assumptions prefix_channel_complete_general.
