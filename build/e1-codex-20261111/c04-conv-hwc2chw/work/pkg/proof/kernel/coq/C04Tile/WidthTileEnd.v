(* A full-tile step of the exact public width state. *)
From Coq Require Import ZArith List Lia.
From C04Spec Require Import Model.
From C04Width Require Import WidthModel.
From C04Tile Require Import GenericTileModel GenericTileFacts WideWidthTileState.
Local Open Scope Z_scope.
Lemma width_state_tile_step : forall F O input zero weights output h n top cn hs cs finish y block k count lo hi,
 0<hs -> 0<cs -> 0<=block -> 4*block<cn -> 0<=k -> 2*(k/2)=k -> 0<count -> k/2+count<=(n+1)/2 ->
 4*((n+1)/2)<=hs -> 0<=y<finish -> finish*hs<=cs ->
 hc_write_tile (width_state F O input zero weights output h n top cn hs cs finish y block k lo hi)
 (output+4*block*cs) hs cs (cn-4*block) finish y 0 (k/2)
 (hc_tile_values (width_tile_raw F input zero weights h n top block lo hi) 0 y (k/2) count 0)
 (hc_tile_values (width_tile_raw F input zero weights h n top block lo hi) 0 y (k/2) count 1)=
 width_state F O input zero weights output h n top cn hs cs finish y block (k+2*count) lo hi.
Proof.
 intros F O input zero weights output h n top cn hs cs finish y block k count lo hi Hhs Hcs HB HC HK HE Hcount HN HH HY HCS.
 assert (HD:(k+2*count)/2=k/2+count).
 { replace (k+2*count) with (k+count*2) by ring;rewrite Z.div_add by lia;reflexivity. }
 assert (HE4:2*((k+2*count)/2)=k+2*count) by (rewrite HD;lia).
 pose proof (Z.div_mod (n+1) 2 ltac:(lia)) as HN2.
 pose proof (Z.mod_pos_bound (n+1) 2 ltac:(lia)) as HNR.
 rewrite <- (width_state_tile F O input zero weights output h n top cn hs cs finish y block k lo hi Hhs Hcs HB HC HK HE ltac:(lia) HH ltac:(lia)).
 rewrite hc_tile_progress_step by (first [reflexivity|lia]).
 rewrite <-HD;apply width_state_tile;lia||assumption.
Qed.
Print Assumptions width_state_tile_step.
