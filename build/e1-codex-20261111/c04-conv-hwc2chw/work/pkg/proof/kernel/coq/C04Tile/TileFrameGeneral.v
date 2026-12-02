(* Exact frame for physical tile writes, independent of stored values. *)
From Coq Require Import ZArith List Bool Lia.
From C04Spec Require Import Model.
From C04Width Require Import WidthModel.
From C04Tile Require Import GenericTileModel GenericTileWriteValues GenericTileFacts WideWidthTileState.
Local Open Scope Z_scope.
Lemma tile_mask_decoded : forall output hs cs cn start finish ow y c x p q,
 hc_decode output hs cs cn start finish ow p=Some q ->
 tile_mask output hs cs cn start finish ow y c x p=
 ((hc_coord_y q<?y) || ((hc_coord_y q<?y+2) && ((hc_coord_c q<?c) || ((hc_coord_c q<?c+4) && (hc_coord_x q<?x))))).
Proof.
 intros output hs cs cn start finish ow y c x p q HD;unfold hc_decode in HD;unfold tile_mask.
 match type of HD with context[if ?v then _ else _]=>destruct v eqn:E end;[|discriminate].
 inversion HD;subst q;reflexivity.
Qed.
Lemma hc_write_tile_frame_general : forall A output hs cs cn finish y c x V0 V1 q nouts,
 0<=nouts ->
 (forall ln,0<=ln<4 -> length(V0 ln)=Z.to_nat nouts) ->
 (forall ln,0<=ln<4 -> length(V1 ln)=Z.to_nat nouts) ->
 (forall ln dy j,0<=ln<4 -> 0<=dy<2 -> 0<=j<nouts ->
 q<>hc_output_address output hs cs (hc_store_channel cn c ln) (hc_store_row finish y dy) x+4*j) ->
 hc_write_tile A output hs cs cn finish y c x V0 V1 q=A q.
Proof.
 intros A output hs cs cn finish y c x V0 V1 q nouts Hcount H0 H1 Haway;unfold hc_write_tile.
 rewrite (hc_write_values_frame (V0 3)).
 2: { intros j Hj;rewrite H0 in Hj by lia;apply Nat2Z.inj_lt in Hj;rewrite Z2Nat.id in Hj by lia;apply (Haway 3 0 (Z.of_nat j));lia. }
 rewrite (hc_write_values_frame (V0 2)).
 2: { intros j Hj;rewrite H0 in Hj by lia;apply Nat2Z.inj_lt in Hj;rewrite Z2Nat.id in Hj by lia;apply (Haway 2 0 (Z.of_nat j));lia. }
 rewrite (hc_write_values_frame (V0 1)).
 2: { intros j Hj;rewrite H0 in Hj by lia;apply Nat2Z.inj_lt in Hj;rewrite Z2Nat.id in Hj by lia;apply (Haway 1 0 (Z.of_nat j));lia. }
 rewrite (hc_write_values_frame (V0 0)).
 2: { intros j Hj;rewrite H0 in Hj by lia;apply Nat2Z.inj_lt in Hj;rewrite Z2Nat.id in Hj by lia;apply (Haway 0 0 (Z.of_nat j));lia. }
 rewrite (hc_write_values_frame (V1 3)).
 2: { intros j Hj;rewrite H1 in Hj by lia;apply Nat2Z.inj_lt in Hj;rewrite Z2Nat.id in Hj by lia;apply (Haway 3 1 (Z.of_nat j));lia. }
 rewrite (hc_write_values_frame (V1 2)).
 2: { intros j Hj;rewrite H1 in Hj by lia;apply Nat2Z.inj_lt in Hj;rewrite Z2Nat.id in Hj by lia;apply (Haway 2 1 (Z.of_nat j));lia. }
 rewrite (hc_write_values_frame (V1 1)).
 2: { intros j Hj;rewrite H1 in Hj by lia;apply Nat2Z.inj_lt in Hj;rewrite Z2Nat.id in Hj by lia;apply (Haway 1 1 (Z.of_nat j));lia. }
 rewrite (hc_write_values_frame (V1 0)).
 2: { intros j Hj;rewrite H1 in Hj by lia;apply Nat2Z.inj_lt in Hj;rewrite Z2Nat.id in Hj by lia;apply (Haway 0 1 (Z.of_nat j));lia. }
 reflexivity.
Qed.
Print Assumptions tile_mask_decoded.
Print Assumptions hc_write_tile_frame_general.
Lemma width_store_address_written_general : forall output hs cs cn finish y block k n nouts ln dy j,
 0<hs -> 0<cs -> 0<=block -> 4*block<cn -> 0<=k -> 2*(k/2)=k -> 0<=nouts -> k/2+nouts<=(n+1)/2 ->
 4*((n+1)/2)<=hs -> 0<=y<finish -> finish*hs<=cs ->
 0<=ln<4 -> 0<=dy<2 -> 0<=j<nouts ->
 width_written output hs cs cn finish y block (k+2*nouts)
 (hc_output_address (output+4*block*cs) hs cs (hc_store_channel (cn-4*block) 0 ln) (hc_store_row finish y dy) (k/2)+4*j)=true.
Proof.
 intros output hs cs cn finish y block k n nouts ln dy j Hhs Hcs HB HC HK HE Hcount HN HH HY HCS HL HD HJ.
 assert (HK4:2*((k+2*nouts)/2)=k+2*nouts).
 { replace (k+2*nouts) with (k+nouts*2) by ring;rewrite Z.div_add by lia;lia. }
 rewrite <- (width_tile_mask output hs cs cn finish y block (k+2*nouts) n _ Hhs Hcs HB HC ltac:(lia) HK4 ltac:(lia) HH ltac:(lia)).
 assert (HLb:0<=hc_store_channel (cn-4*block) 0 ln<cn-4*block /\ hc_store_channel (cn-4*block) 0 ln<4).
 { unfold hc_store_channel;pose proof (Z.le_min_l ln (cn-4*block-0-1));pose proof (Z.le_min_r ln (cn-4*block-0-1));split;[split;[apply Z.add_nonneg_nonneg;[lia|apply Z.min_glb;lia]|lia]|lia]. }
 assert (HRb:y<=hc_store_row finish y dy<finish /\ hc_store_row finish y dy<y+2).
 { unfold hc_store_row;pose proof (Z.le_min_l (y+dy) (finish-1));pose proof (Z.le_min_r (y+dy) (finish-1));split;[split;[apply Z.min_glb;lia|lia]|lia]. }
 pose proof (Z.div_mod (n+1) 2 ltac:(lia)) as HN2.
 pose proof (Z.mod_pos_bound (n+1) 2 ltac:(lia)) as HNR.
 replace (hc_output_address (output+4*block*cs) hs cs (hc_store_channel (cn-4*block) 0 ln) (hc_store_row finish y dy) (k/2)+4*j)
 with (hc_output_address (output+4*block*cs) hs cs (hc_store_channel (cn-4*block) 0 ln) (hc_store_row finish y dy) (k/2+j)) by (unfold hc_output_address;ring).
 pose proof (hc_tile_decode_address (output+4*block*cs) hs cs (cn-4*block) y finish ((n+1)/2)
 (hc_store_channel (cn-4*block) 0 ln) (hc_store_row finish y dy) (k/2+j) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HH HCS) as HDecode.
 rewrite (tile_mask_decoded _ _ _ _ _ _ _ y 0 ((k+2*nouts)/2) _ _ HDecode).
 cbv beta iota zeta delta [hc_coord_y hc_coord_c hc_coord_x].
 rewrite Bool.orb_true_iff;right;rewrite Bool.andb_true_iff;split;[apply Z.ltb_lt;lia|].
 rewrite Bool.orb_true_iff;right;rewrite Bool.andb_true_iff;split;apply Z.ltb_lt;lia.
Qed.
Print Assumptions width_store_address_written_general.
