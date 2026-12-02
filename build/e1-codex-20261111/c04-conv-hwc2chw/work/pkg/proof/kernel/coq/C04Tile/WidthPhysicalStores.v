(* Exact physical store order, including the final row and channel aliases. *)
From Coq Require Import ZArith List Bool Lia.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Join Require Import JoinModel OutputBridge.
From C04Tile Require Import GenericTileModel StorePacking WidthObservedOpaque ClampObservation.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque n_vminq_f32 n_vmaxq_f32.
Lemma physical_address0 : forall output hs cs cn finish y block k ln,
 y<finish -> 2*(k/2)=k ->
 c04_channel (output+hs*y+4*block*cs) cs (cn-4*block) ln+2*k=
 hc_output_address (output+4*block*cs) hs cs (hc_store_channel (cn-4*block) 0 ln) (hc_store_row finish y 0) (k/2).
Proof.
 intros;unfold c04_channel,hc_output_address,hc_store_channel,hc_store_row.
 rewrite !Z.add_0_r,!Z.sub_0_r,Z.add_0_l;rewrite (Z.min_l y (finish-1)) by lia.
 replace (4*(k/2)) with (2*k) by lia;ring.
Qed.
Lemma physical_address1 : forall output hs cs cn finish y block k ln,
 y<finish -> 2*(k/2)=k ->
 c04_channel (c04_output1 output hs y finish+4*block*cs) cs (cn-4*block) ln+2*k=
 hc_output_address (output+4*block*cs) hs cs (hc_store_channel (cn-4*block) 0 ln) (hc_store_row finish y 1) (k/2).
Proof.
 intros;unfold c04_channel,hc_output_address,hc_store_channel,hc_store_row,c04_output1.
 rewrite !Z.sub_0_r,Z.add_0_l;replace (4*(k/2)) with (2*k) by lia.
 destruct (Z.ltb_spec finish (y+2));[replace (finish-1) with y by lia;rewrite (Z.min_r (y+1) y) by lia|rewrite (Z.min_l (y+1) (finish-1)) by lia];ring.
Qed.
Lemma store_zip1_low : forall O p X Y,
 put_store_two O p (n_vget_low_f32(n_vzip1q_f32 X Y))=
 hc_write_values O p [of32(lane 0 X);of32(lane 0 Y)].
Proof. intros;rewrite zip1_low,store_two_values;reflexivity. Qed.
Lemma store_zip1_high : forall O p X Y,
 put_store_two O p (n_vget_high_f32(n_vzip1q_f32 X Y))=
 hc_write_values O p [of32(lane 1 X);of32(lane 1 Y)].
Proof. intros;rewrite zip1_high,store_two_values;reflexivity. Qed.
Lemma store_zip2_low : forall O p X Y,
 put_store_two O p (n_vget_low_f32(n_vzip2q_f32 X Y))=
 hc_write_values O p [of32(lane 2 X);of32(lane 2 Y)].
Proof. intros;rewrite zip2_low,store_two_values;reflexivity. Qed.
Lemma store_zip2_high : forall O p X Y,
 put_store_two O p (n_vget_high_f32(n_vzip2q_f32 X Y))=
 hc_write_values O p [of32(lane 3 X);of32(lane 3 Y)].
Proof. intros;rewrite zip2_high,store_two_values;reflexivity. Qed.
Definition physical_width_store OC output hs cs cn finish y block k lo hi R0 R1 R2 R3 :=
let OC:=put_store_two OC (c04_channel (c04_output1 output hs y finish+4*block*cs) cs (cn-4*block) 0+2*k) (n_vget_low_f32(n_vzip1q_f32(clamp_reg R1 lo hi)(clamp_reg R3 lo hi))) in
let OC:=put_store_two OC (c04_channel (c04_output1 output hs y finish+4*block*cs) cs (cn-4*block) 1+2*k) (n_vget_high_f32(n_vzip1q_f32(clamp_reg R1 lo hi)(clamp_reg R3 lo hi))) in
let OC:=put_store_two OC (c04_channel (c04_output1 output hs y finish+4*block*cs) cs (cn-4*block) 2+2*k) (n_vget_low_f32(n_vzip2q_f32(clamp_reg R1 lo hi)(clamp_reg R3 lo hi))) in
let OC:=put_store_two OC (c04_channel (c04_output1 output hs y finish+4*block*cs) cs (cn-4*block) 3+2*k) (n_vget_high_f32(n_vzip2q_f32(clamp_reg R1 lo hi)(clamp_reg R3 lo hi))) in
let OC:=put_store_two OC (c04_channel (output+hs*y+4*block*cs) cs (cn-4*block) 0+2*k) (n_vget_low_f32(n_vzip1q_f32(clamp_reg R0 lo hi)(clamp_reg R2 lo hi))) in
let OC:=put_store_two OC (c04_channel (output+hs*y+4*block*cs) cs (cn-4*block) 1+2*k) (n_vget_high_f32(n_vzip1q_f32(clamp_reg R0 lo hi)(clamp_reg R2 lo hi))) in
let OC:=put_store_two OC (c04_channel (output+hs*y+4*block*cs) cs (cn-4*block) 2+2*k) (n_vget_low_f32(n_vzip2q_f32(clamp_reg R0 lo hi)(clamp_reg R2 lo hi))) in
let OC:=put_store_two OC (c04_channel (output+hs*y+4*block*cs) cs (cn-4*block) 3+2*k) (n_vget_high_f32(n_vzip2q_f32(clamp_reg R0 lo hi)(clamp_reg R2 lo hi))) in
OC.
Lemma physical_width_store_eq : forall OC output hs cs cn finish y block k lo hi R0 R1 R2 R3,
 y<finish ->2*(k/2)=k ->
 physical_width_store OC output hs cs cn finish y block k lo hi R0 R1 R2 R3=
 width_store_tile OC output hs cs cn finish y block k lo hi R0 R1 R2 R3.
Proof.
 intros;unfold physical_width_store,width_store_tile,hc_write_tile.
 repeat rewrite store_zip1_low;repeat rewrite store_zip1_high;repeat rewrite store_zip2_low;repeat rewrite store_zip2_high.
 repeat rewrite (physical_address0 output hs cs cn finish y block k) by assumption;repeat rewrite (physical_address1 output hs cs cn finish y block k) by assumption;reflexivity.
Qed.
Print Assumptions physical_address0.
Print Assumptions physical_address1.
Print Assumptions physical_width_store_eq.
