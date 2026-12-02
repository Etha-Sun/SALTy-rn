(* Exact one-value stores of the final output position. *)
From Coq Require Import ZArith List.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Join Require Import JoinModel.
From C04Lane Require Import OutputLane.
From C04Tile Require Import GenericTileModel ClampObservation WidthPhysicalStores.
Import ListNotations.
Local Open Scope Z_scope.
Definition width_store_one OC output hs cs cn finish y block k lo hi R0 R1 :=
 hc_write_tile OC (output+4*block*cs) hs cs (cn-4*block) finish y 0 (k/2)
 (fun j=>[of32(lane j(clamp_reg R0 lo hi))]) (fun j=>[of32(lane j(clamp_reg R1 lo hi))]).
Lemma store_lane_values : forall OC p V ln,
 put_store_lane OC p V ln=hc_write_values OC p [of32(lane ln V)].
Proof. reflexivity. Qed.
Definition physical_store_one OC output hs cs cn finish y block k lo hi R0 R1 :=
let OC:=put_store_lane OC (c04_channel (c04_output1 output hs y finish+4*block*cs) cs (cn-4*block) 0+2*k) (clamp_reg R1 lo hi) 0 in
let OC:=put_store_lane OC (c04_channel (c04_output1 output hs y finish+4*block*cs) cs (cn-4*block) 1+2*k) (clamp_reg R1 lo hi) 1 in
let OC:=put_store_lane OC (c04_channel (c04_output1 output hs y finish+4*block*cs) cs (cn-4*block) 2+2*k) (clamp_reg R1 lo hi) 2 in
let OC:=put_store_lane OC (c04_channel (c04_output1 output hs y finish+4*block*cs) cs (cn-4*block) 3+2*k) (clamp_reg R1 lo hi) 3 in
let OC:=put_store_lane OC (c04_channel (output+hs*y+4*block*cs) cs (cn-4*block) 0+2*k) (clamp_reg R0 lo hi) 0 in
let OC:=put_store_lane OC (c04_channel (output+hs*y+4*block*cs) cs (cn-4*block) 1+2*k) (clamp_reg R0 lo hi) 1 in
let OC:=put_store_lane OC (c04_channel (output+hs*y+4*block*cs) cs (cn-4*block) 2+2*k) (clamp_reg R0 lo hi) 2 in
let OC:=put_store_lane OC (c04_channel (output+hs*y+4*block*cs) cs (cn-4*block) 3+2*k) (clamp_reg R0 lo hi) 3 in
OC.
Lemma physical_store_one_eq : forall OC output hs cs cn finish y block k lo hi R0 R1,
 y<finish ->2*(k/2)=k ->
 physical_store_one OC output hs cs cn finish y block k lo hi R0 R1=width_store_one OC output hs cs cn finish y block k lo hi R0 R1.
Proof.
 intros;unfold physical_store_one,width_store_one,hc_write_tile;repeat rewrite store_lane_values.
 repeat rewrite (physical_address0 output hs cs cn finish y block k) by assumption;repeat rewrite (physical_address1 output hs cs cn finish y block k) by assumption;reflexivity.
Qed.
Print Assumptions physical_store_one_eq.
