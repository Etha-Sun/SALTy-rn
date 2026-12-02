From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import IntLib.
Require Export KernelLayout.
Local Open Scope Z_scope.
Lemma shifted_progress : forall N nc count,
 (N-nc) mod 16=0 ->(N-(nc-16*count)) mod 16=0.
Proof.
 intros;replace (N-(nc-16*count)) with (N-nc+count*16) by ring.
 rewrite Z.mod_add by lia;assumption.
Qed.
Lemma cleanup_next_tile : forall N nc,
 0<nc<=N ->(N-nc) mod 16=0 ->
 tile_done N (nc-Z.min 16 nc)=tile_done N nc+1.
Proof.
 intros N nc Hnc HE.
 destruct(Z_le_gt_dec 16 nc) as [HL|HL].
 - rewrite Z.min_l by lia;replace 16 with (16*1) at 1 by ring;apply tile_done_step.
 - rewrite Z.min_r by lia;replace (nc-nc) with 0 by ring.
   unfold tile_done.
   pose proof(Z.div_mod (N-nc) 16 ltac:(lia));rewrite HE in *.
   replace (N-0+15) with ((N-nc)/16*16+(nc+15)) by lia.
   replace (N-nc+15) with ((N-nc)/16*16+15) by lia.
   rewrite !Z.div_add_l by lia.
   assert ((nc+15)/16=1) by (symmetry;apply Z.div_unique with (r:=nc-1);lia).
   change (15/16) with 0;lia.
Qed.
Lemma output_pointer_advance : forall N stride cb tile,
 0<=tile ->16*(tile+1)<N ->tile+1<panel_count N ->0<=stride ->
 output_layout N stride ->0<cb ->
 cb+4*output_extent N stride<=18446744073709551615 ->
 unsigned_last_nbits (unsigned_last_nbits (cb+4*(tile*cell_stride stride)) 64+stride) 64=
 cb+4*((tile+1)*cell_stride stride).
Proof.
 intros N stride cb tile HT HN HP HS HL HC HCmax.
 pose proof(output_bounds N stride tile 0 ltac:(lia) HS ltac:(lia) ltac:(lia) ltac:(lia)) as [Hoff Hoffmax].
 pose proof(output_bounds N stride (tile+1) 0 ltac:(lia) HS ltac:(lia) ltac:(lia) ltac:(lia)) as [Hnext Hnextmax].
 pose proof(large_layout_stride N stride ltac:(lia) HL) as Hstride.
 fold (cell_stride stride) in Hoff,Hoffmax,Hnext,Hnextmax.
 rewrite (u64_small (cb+4*(tile*cell_stride stride))) by lia.
 replace (cb+4*(tile*cell_stride stride)+stride) with (cb+4*((tile+1)*cell_stride stride)) by nia.
 rewrite u64_small by lia;reflexivity.
Qed.
Print Assumptions shifted_progress.
Print Assumptions cleanup_next_tile.
Print Assumptions output_pointer_advance.
