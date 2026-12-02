(* Observed final-window vectors provide one or two public output values. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Actual Require Import PixelRaw RegisterObservation.
From C04Tile Require Import GenericTileModel WideWidthTileState ClampObservation.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque nl_fma nl_fmin nl_fmax step_A order_A.
Lemma observed_tile_two : forall F input zero weights h n top y x dy block lo hi X Y,
 reg_observes X (fun j=>raw_A F input zero weights h n top (y+dy) x block j) ->
 reg_observes Y (fun j=>raw_A F input zero weights h n top (y+dy) (x+1) block j) ->
 forall j,0<=j<4 ->Forall2 fp_related
 [of32(lane j(clamp_reg X lo hi));of32(lane j(clamp_reg Y lo hi))]
 (hc_tile_values (WideWidthTileState.width_tile_raw F input zero weights h n top block (bits32 lo) (bits32 hi)) 0 y x 2 dy j).
Proof.
 intros F input zero weights h n top y x dy block lo hi X Y HX HY j HJ.
 change (Forall2 fp_related [of32(lane j(clamp_reg X lo hi));of32(lane j(clamp_reg Y lo hi))]
 [fp32_of_bits(pixel_A F input zero weights h n top (y+dy) (x+0) block j (bits32 lo) (bits32 hi));fp32_of_bits(pixel_A F input zero weights h n top (y+dy) (x+1) block j (bits32 lo) (bits32 hi))]).
 rewrite Z.add_0_r;exact (observed_pair X Y _ _ lo hi j HX HY HJ).
Qed.
Lemma observed_tile_one : forall F input zero weights h n top y x dy block lo hi X,
 reg_observes X (fun j=>raw_A F input zero weights h n top (y+dy) x block j) ->
 forall j,0<=j<4 ->Forall2 fp_related [of32(lane j(clamp_reg X lo hi))]
 (hc_tile_values (WideWidthTileState.width_tile_raw F input zero weights h n top block (bits32 lo) (bits32 hi)) 0 y x 1 dy j).
Proof.
 intros F input zero weights h n top y x dy block lo hi X HX j HJ.
 change (Forall2 fp_related [of32(lane j(clamp_reg X lo hi))]
 [fp32_of_bits(pixel_A F input zero weights h n top (y+dy) (x+0) block j (bits32 lo) (bits32 hi))]).
 rewrite Z.add_0_r;constructor;[|constructor].
 exact (observed_lane_of_bits (clamp_reg X lo hi) (fun i=>nl_fmin(nl_fmax(raw_A F input zero weights h n top (y+dy) x block i)(bits32 lo))(bits32 hi)) j (clamp_reg_observes X _ lo hi HX) HJ).
Qed.
Print Assumptions observed_tile_two.
Print Assumptions observed_tile_one.
