(* The observable result of one exact full-width vector tile. *)
From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Width Require Import WidthModel.
From C04Actual Require Import PixelRaw RegisterObservation.
From C04Tile Require Import GenericTileModel WidthTileState WidthTileStep ClampObservation StoreObservation.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque nl_fmin nl_fmax nl_fma step_A order_A.
Definition width_store_tile OC output hs cs cn finish y block k lo hi R0 R1 R2 R3 :=
 hc_write_tile OC (output+4*block*cs) hs cs (cn-4*block) finish y 0 (k/2)
 (fun j=>[of32(lane j(clamp_reg R0 lo hi));of32(lane j(clamp_reg R2 lo hi))])
 (fun j=>[of32(lane j(clamp_reg R1 lo hi));of32(lane j(clamp_reg R3 lo hi))]).
Lemma width_store_related : forall F O OC input zero weights output h n top cn hs cs finish y block k lo hi R0 R1 R2 R3,
 0<hs -> 0<cs -> 0<=block -> 4*block<cn -> 0<=k -> 2*(k/2)=k -> k+4<=n ->
 4*((n+1)/2)<=hs -> 0<=y<finish -> finish*hs<=cs ->
 reg_observes R0 (fun j=>raw_A F input zero weights h n top y (k/2) block j) ->
 reg_observes R1 (fun j=>raw_A F input zero weights h n top (y+1) (k/2) block j) ->
 reg_observes R2 (fun j=>raw_A F input zero weights h n top y (k/2+1) block j) ->
 reg_observes R3 (fun j=>raw_A F input zero weights h n top (y+1) (k/2+1) block j) ->
 state_related OC (width_state F O input zero weights output h n top cn hs cs finish y block k (bits32 lo) (bits32 hi)) ->
 state_related (width_store_tile OC output hs cs cn finish y block k lo hi R0 R1 R2 R3)
 (width_state F O input zero weights output h n top cn hs cs finish y block (k+4) (bits32 lo) (bits32 hi)).
Proof.
 intros F O OC input zero weights output h n top cn hs cs finish y block k lo hi R0 R1 R2 R3
 Hhs Hcs HB HC HK HE HN HH HY HCS HO0 HO1 HO2 HO3 HS.
 rewrite <- (width_state_full_step F O input zero weights output h n top cn hs cs finish y block k (bits32 lo) (bits32 hi) Hhs Hcs HB HC HK HE HN HH HY HCS).
 unfold width_store_tile;apply related_hc_write_tile;[exact HS| |].
 - intros j Hj.
 change (Forall2 fp_related [of32(lane j(clamp_reg R0 lo hi));of32(lane j(clamp_reg R2 lo hi))]
 [fp32_of_bits(pixel_A F input zero weights h n top (y+0) (k/2+0) block j (bits32 lo) (bits32 hi));fp32_of_bits(pixel_A F input zero weights h n top (y+0) (k/2+1) block j (bits32 lo) (bits32 hi))]).
 rewrite !Z.add_0_r.
 exact (observed_pair R0 R2 (fun j=>raw_A F input zero weights h n top y (k/2) block j) (fun j=>raw_A F input zero weights h n top y (k/2+1) block j) lo hi j HO0 HO2 Hj).
 - intros j Hj.
 change (Forall2 fp_related [of32(lane j(clamp_reg R1 lo hi));of32(lane j(clamp_reg R3 lo hi))]
 [fp32_of_bits(pixel_A F input zero weights h n top (y+1) (k/2+0) block j (bits32 lo) (bits32 hi));fp32_of_bits(pixel_A F input zero weights h n top (y+1) (k/2+1) block j (bits32 lo) (bits32 hi))]).
 rewrite !Z.add_0_r.
 exact (observed_pair R1 R3 (fun j=>raw_A F input zero weights h n top (y+1) (k/2) block j) (fun j=>raw_A F input zero weights h n top (y+1) (k/2+1) block j) lo hi j HO1 HO3 Hj).
Qed.
Print Assumptions width_store_related.
