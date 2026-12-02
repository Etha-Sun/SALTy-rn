From Coq Require Import ZArith List Lia.
From C04Spec Require Import Model Memory.
From C04Join Require Import JoinModel OutputWindowsAll.
From C04Tile Require Import GenericTileModel.
Local Open Scope Z_scope.
Lemma output_window_suffix : forall W p remaining count,
 0<=count<=remaining ->output_window W p remaining ->
 output_window W(p+count*4)(remaining-count).
Proof.
 intros W p r n HN[Hnd HW];split;[exact Hnd|];intros j HJ.
 replace(p+n*4+4*j)with(p+4*(n+j))by ring;apply HW;lia.
Qed.
Lemma native_tile_address0 : forall output hs cs cn finish y c x lane,
 0<=y<finish ->
 c04_channel(output+hs*y+c*cs)cs(cn-c)lane+4*x=
 hc_output_address output hs cs(hc_store_channel cn c lane)(hc_store_row finish y 0)x.
Proof.
 intros;unfold c04_channel,hc_output_address,hc_store_channel,hc_store_row.
 rewrite Z.add_0_r,(Z.min_l y (finish-1) ltac:(lia));ring.
Qed.
Lemma native_output1 : forall output hs y finish,
 0<=y<finish ->c04_output1 output hs y finish=output+hs*Z.min(y+1)(finish-1).
Proof.
 intros;unfold c04_output1;destruct(Z.ltb_spec finish(y+2)).
 - rewrite Z.min_r by lia;replace(finish-1)with y by lia;reflexivity.
 - rewrite Z.min_l by lia;reflexivity.
Qed.
Lemma native_tile_address1 : forall output hs cs cn finish y c x lane,
 0<=y<finish ->
 c04_channel(c04_output1 output hs y finish+c*cs)cs(cn-c)lane+4*x=
 hc_output_address output hs cs(hc_store_channel cn c lane)(hc_store_row finish y 1)x.
Proof.
 intros;rewrite native_output1 by assumption.
 unfold c04_channel,hc_output_address,hc_store_channel,hc_store_row;ring.
Qed.
Lemma native_tile_as_generic : forall O output hs cs cn finish y c x V0 V1,
 0<=y<finish ->
 let p:=fun lane dy=>if Z.eqb dy 0 then c04_channel(output+hs*y+c*cs)cs(cn-c)lane+4*x
 else c04_channel(c04_output1 output hs y finish+c*cs)cs(cn-c)lane+4*x in
 hc_write_values
 (hc_write_values
 (hc_write_values
 (hc_write_values
 (hc_write_values
 (hc_write_values
 (hc_write_values
 (hc_write_values O(p 0 1)(V1 0))(p 1 1)(V1 1))(p 2 1)(V1 2))(p 3 1)(V1 3))
 (p 0 0)(V0 0))(p 1 0)(V0 1))(p 2 0)(V0 2))(p 3 0)(V0 3)=
 hc_write_tile O output hs cs cn finish y c x V0 V1.
Proof.
 intros O output hs cs cn finish y c x V0 V1 HR.
 cbn zeta;cbn [Z.eqb];unfold hc_write_tile.
 repeat rewrite (native_tile_address0 output hs cs cn finish y c x) by exact HR.
 repeat rewrite (native_tile_address1 output hs cs cn finish y c x) by exact HR.
 reflexivity.
Qed.
Print Assumptions output_window_suffix.
Print Assumptions native_tile_address0.
Print Assumptions native_output1.
Print Assumptions native_tile_address1.
Print Assumptions native_tile_as_generic.
