(* Advance by any positive tile width, retaining the exact frame. *)
From Coq Require Import ZArith List Bool Lia.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Width Require Import WidthModel.
From C04Actual Require Import InitialFacts.
From C04Tile Require Import GenericTileModel GenericTileWriteValues WideWidthTileState WidthTileEnd StoreObservation TileFrameGeneral WidthProgressStep.
Local Open Scope Z_scope.
Lemma width_progress_tile_step : forall F O OC input zero weights output h n top cn hs cs finish y block k count lo hi V0 V1,
 0<hs ->0<cs ->0<=block ->4*block<cn ->0<=k ->2*(k/2)=k ->0<count ->k/2+count<=(n+1)/2 ->
 4*((n+1)/2)<=hs ->0<=y<finish ->finish*hs<=cs ->
 (forall ln,0<=ln<4 ->Forall2 fp_related (V0 ln) (hc_tile_values (WideWidthTileState.width_tile_raw F input zero weights h n top block (bits32 lo) (bits32 hi)) 0 y (k/2) count 0 ln)) ->
 (forall ln,0<=ln<4 ->Forall2 fp_related (V1 ln) (hc_tile_values (WideWidthTileState.width_tile_raw F input zero weights h n top block (bits32 lo) (bits32 hi)) 0 y (k/2) count 1 ln)) ->
 width_progress F O OC input zero weights output h n top cn hs cs finish y block k (bits32 lo) (bits32 hi) ->
 width_progress F O (hc_write_tile OC (output+4*block*cs) hs cs (cn-4*block) finish y 0 (k/2) V0 V1)
 input zero weights output h n top cn hs cs finish y block (k+2*count) (bits32 lo) (bits32 hi).
Proof.
 intros F O OC input zero weights output h n top cn hs cs finish y block k count lo hi V0 V1
 Hhs Hcs HB HC HK HE Hcount HN HH HY HCS HV0 HV1 HP.
 assert (HS:state_related OC (width_state F O input zero weights output h n top cn hs cs finish y block k (bits32 lo) (bits32 hi))).
 { destruct HP as [[HZ HO]|[_ [HS HF]]];[subst k OC;rewrite width_state_zero;apply state_related_refl|exact HS]. }
 assert (HF:forall p,width_written output hs cs cn finish y block k p=false ->OC p=O p).
 { destruct HP as [[HZ HO]|[_ [HS' HF]]];[subst OC;reflexivity|exact HF]. }
 right;split;[lia|];split.
 - rewrite <- (width_state_tile_step F O input zero weights output h n top cn hs cs finish y block k count (bits32 lo) (bits32 hi) Hhs Hcs HB HC HK HE Hcount HN HH HY HCS).
   apply related_hc_write_tile;assumption.
 - intros p HM.
   rewrite (hc_write_tile_frame_general OC (output+4*block*cs) hs cs (cn-4*block) finish y 0 (k/2) V0 V1 p count);[apply HF|lia| | |].
   + destruct (width_written output hs cs cn finish y block k p) eqn:E;[|reflexivity].
     pose proof (width_mask_mono output hs cs cn finish y block k (k+2*count) p ltac:(lia) E);congruence.
   + intros ln HL;rewrite <-(hc_tile_values_length (WideWidthTileState.width_tile_raw F input zero weights h n top block (bits32 lo) (bits32 hi)) 0 y (k/2) count 0 ln).
     apply Forall2_length with (R:=fp_related);apply HV0;assumption.
   + intros ln HL;rewrite <-(hc_tile_values_length (WideWidthTileState.width_tile_raw F input zero weights h n top block (bits32 lo) (bits32 hi)) 0 y (k/2) count 1 ln).
     apply Forall2_length with (R:=fp_related);apply HV1;assumption.
   + intros ln dy j HL HD HJ Eq;subst p.
     pose proof (width_store_address_written_general output hs cs cn finish y block k n count ln dy j
 Hhs Hcs HB HC HK HE ltac:(lia) HN HH HY HCS HL HD HJ);congruence.
Qed.
Print Assumptions width_progress_tile_step.
