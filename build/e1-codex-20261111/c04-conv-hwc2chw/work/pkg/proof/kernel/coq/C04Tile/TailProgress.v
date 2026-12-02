(* Complete the current channel block using the observed final tile. *)
From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Join Require Import JoinModel.
From C04Width Require Import WidthModel.
From C04Actual Require Import PixelRaw RegisterObservation.
From C04Tile Require Import GenericTileModel ClampObservation WidthObservedOpaque TailPhysicalStores TailTileValues WidthProgressGeneric ChannelFinalFacts.
Import ListNotations.
Local Open Scope Z_scope.
Lemma tail_channel_two : forall F O O0 OC input zero weights output h n top cn hs cs start finish y block k lo hi R0 R1 R2 R3,
0<hs ->0<cs ->0<=block ->4*block<cn ->0<=k ->2*(k/2)=k ->k/2+2=(n+1)/2 ->
4*((n+1)/2)<=hs ->0<=y<finish ->finish*hs<=cs ->
reg_observes R0 (fun j=>raw_A F input zero weights h n top (y) (k/2) block j) ->
reg_observes R1 (fun j=>raw_A F input zero weights h n top (y+1) (k/2) block j) ->
reg_observes R2 (fun j=>raw_A F input zero weights h n top (y) (k/2+1) block j) ->
reg_observes R3 (fun j=>raw_A F input zero weights h n top (y+1) (k/2+1) block j) ->
c04_progress F O O0 input zero weights output h n top cn hs cs start finish y (4*block) lo hi ->
prefix_frame O O0 output hs cs cn start finish y (4*block) ((n+1)/2) ->
width_progress F O0 OC input zero weights output h n top cn hs cs finish y block k (bits32 lo) (bits32 hi) ->
c04_progress F O (width_store_tile OC output hs cs cn finish y block k lo hi R0 R1 R2 R3) input zero weights output h n top cn hs cs start finish y (4*(block+1)) lo hi /\
prefix_frame O (width_store_tile OC output hs cs cn finish y block k lo hi R0 R1 R2 R3) output hs cs cn start finish y (4*(block+1)) ((n+1)/2).
Proof.
intros F O O0 OC input zero weights output h n top cn hs cs start finish y block k lo hi R0 R1 R2 R3 Hhs Hcs HB HC HK HE HEnd HH HY HCS HO0 HO1 HO2 HO3 HP HF HW.
assert (HS:width_progress F O0 (width_store_tile OC output hs cs cn finish y block k lo hi R0 R1 R2 R3) input zero weights output h n top cn hs cs finish y block (k+2*2) (bits32 lo) (bits32 hi)).
{ unfold width_store_tile;apply width_progress_tile_step;try assumption;try lia.
- apply (observed_tile_two F input zero weights h n top y (k/2) 0 block lo hi R0 R2);rewrite ?Z.add_0_r;assumption.
- apply (observed_tile_two F input zero weights h n top y (k/2) 1 block lo hi R1 R3);rewrite ?Z.add_0_r;assumption.
}
split.
- exact (progress_channel_complete_general F O O0 (width_store_tile OC output hs cs cn finish y block k lo hi R0 R1 R2 R3) input zero weights output h n top cn hs cs start finish y block (k+2*2) lo hi ltac:(lia) HC ltac:(lia) HP HS).
- exact (prefix_channel_complete_general F O O0 (width_store_tile OC output hs cs cn finish y block k lo hi R0 R1 R2 R3) input zero weights output h n top cn hs cs start finish y block (k+2*2) (bits32 lo) (bits32 hi) ltac:(lia) HC ltac:(lia) HF HS).
Qed.
Print Assumptions tail_channel_two.
Lemma tail_channel_one : forall F O O0 OC input zero weights output h n top cn hs cs start finish y block k lo hi R0 R1,
0<hs ->0<cs ->0<=block ->4*block<cn ->0<=k ->2*(k/2)=k ->k/2+1=(n+1)/2 ->
4*((n+1)/2)<=hs ->0<=y<finish ->finish*hs<=cs ->
reg_observes R0 (fun j=>raw_A F input zero weights h n top (y) (k/2) block j) ->
reg_observes R1 (fun j=>raw_A F input zero weights h n top (y+1) (k/2) block j) ->
c04_progress F O O0 input zero weights output h n top cn hs cs start finish y (4*block) lo hi ->
prefix_frame O O0 output hs cs cn start finish y (4*block) ((n+1)/2) ->
width_progress F O0 OC input zero weights output h n top cn hs cs finish y block k (bits32 lo) (bits32 hi) ->
c04_progress F O (width_store_one OC output hs cs cn finish y block k lo hi R0 R1) input zero weights output h n top cn hs cs start finish y (4*(block+1)) lo hi /\
prefix_frame O (width_store_one OC output hs cs cn finish y block k lo hi R0 R1) output hs cs cn start finish y (4*(block+1)) ((n+1)/2).
Proof.
intros F O O0 OC input zero weights output h n top cn hs cs start finish y block k lo hi R0 R1 Hhs Hcs HB HC HK HE HEnd HH HY HCS HO0 HO1 HP HF HW.
assert (HS:width_progress F O0 (width_store_one OC output hs cs cn finish y block k lo hi R0 R1) input zero weights output h n top cn hs cs finish y block (k+2*1) (bits32 lo) (bits32 hi)).
{ unfold width_store_one;apply width_progress_tile_step;try assumption;try lia.
- apply (observed_tile_one F input zero weights h n top y (k/2) 0 block lo hi R0);rewrite ?Z.add_0_r;assumption.
- apply (observed_tile_one F input zero weights h n top y (k/2) 1 block lo hi R1);rewrite ?Z.add_0_r;assumption.
}
split.
- exact (progress_channel_complete_general F O O0 (width_store_one OC output hs cs cn finish y block k lo hi R0 R1) input zero weights output h n top cn hs cs start finish y block (k+2*1) lo hi ltac:(lia) HC ltac:(lia) HP HS).
- exact (prefix_channel_complete_general F O O0 (width_store_one OC output hs cs cn finish y block k lo hi R0 R1) input zero weights output h n top cn hs cs start finish y block (k+2*1) (bits32 lo) (bits32 hi) ltac:(lia) HC ltac:(lia) HF HS).
Qed.
Print Assumptions tail_channel_one.
