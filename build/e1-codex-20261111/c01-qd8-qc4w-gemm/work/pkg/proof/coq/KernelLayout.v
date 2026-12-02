From Coq Require Import ZArith List Lia.
Require Export KernelMachine.
Local Open Scope Z_scope.
Lemma active_tile_bounds : forall N nc,
 0<nc<=N ->(N-nc) mod 16=0 ->
 0<=tile_done N nc<panel_count N /\ 16*tile_done N nc=N-nc.
Proof.
 intros N nc Hnc HE;pose proof(tile_done_exact N nc HE) as HD.
 pose proof(tile_done_nonnegative N nc ltac:(lia)) as HP.
 split;[split;[assumption|]|assumption].
 unfold panel_count.
 pose proof(Z.div_mod (N+15) 16 ltac:(lia)).
 pose proof(Z.mod_pos_bound (N+15) 16 ltac:(lia));nia.
Qed.
Lemma active_tile_window : forall N nc stride width,
 0<nc<=N ->(N-nc) mod 16=0 ->0<=stride ->width=Z.min 16 nc ->
 tile_width_ok N (tile_done N nc) width /\
 0<=tile_done N nc*(stride/4) /\
 tile_done N nc*(stride/4)+width<=output_extent N stride.
Proof.
 intros N nc stride width Hnc HE HS HW.
 destruct(active_tile_bounds N nc Hnc HE) as [HT HD].
 assert (HL:0<=width<=16 /\ width<=N-16*tile_done N nc).
 { subst width;split;[split;[apply Z.min_glb;lia|apply Z.le_min_l]|rewrite HD;replace (N-(N-nc)) with nc by lia;apply Z.le_min_r]. }
 split.
 - unfold tile_width_ok;split;[assumption|rewrite HD;replace (N-(N-nc)) with nc by lia;assumption].
 - eapply output_bounds;try eassumption;lia.
Qed.
Lemma active_tile_bytes : forall N nc stride,
 output_layout N stride ->0<nc<=N ->(N-nc) mod 16=0 ->
 tile_done N nc*stride=4*(tile_done N nc*cell_stride stride).
Proof.
 intros N nc stride [HN|HS] Hnc HE.
 - pose proof(active_tile_bounds N nc Hnc HE) as [[HT HP] HD].
   assert (E:tile_done N nc=0) by lia;rewrite E;ring.
 - unfold cell_stride;pose proof(Z.div_mod stride 4 ltac:(lia)) as HD.
   rewrite HS in HD;nia.
Qed.
Print Assumptions active_tile_window.
Print Assumptions active_tile_bytes.

Lemma next_tile_window : forall N nc stride,
 32<=nc<=N ->(N-nc) mod 16=0 ->0<=stride ->
 0<=(tile_done N nc+1)*(stride/4) /\
 (tile_done N nc+1)*(stride/4)+16<=output_extent N stride.
Proof.
 intros N nc stride Hnc HE HS.
 destruct(active_tile_bounds N nc ltac:(lia) HE) as [HT HD].
 assert (HN:0<=tile_done N nc+1<panel_count N).
 { split;[lia|];unfold panel_count.
   pose proof(Z.div_mod (N+15) 16 ltac:(lia)).
   pose proof(Z.mod_pos_bound (N+15) 16 ltac:(lia));nia. }
 eapply output_bounds;try eassumption;lia.
Qed.
Lemma large_layout_stride : forall N stride,
 16<N ->output_layout N stride ->stride=4*cell_stride stride.
Proof.
 intros N stride HN [HL|HS];[lia|].
 unfold cell_stride;pose proof(Z.div_mod stride 4 ltac:(lia));rewrite HS in *;lia.
Qed.
Print Assumptions next_tile_window.
Print Assumptions large_layout_stride.
