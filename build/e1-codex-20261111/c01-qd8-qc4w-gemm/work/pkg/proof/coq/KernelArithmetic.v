From Coq Require Import ZArith List Lia.
Require Export VectorModel.
Local Open Scope Z_scope.
Lemma tile_done_nonnegative : forall N nc,
 nc<=N ->0<=tile_done N nc.
Proof. intros;unfold tile_done;apply Z.div_pos;lia. Qed.
Lemma tile_done_bounds : forall N nc count,
 0<=count ->16*count<=nc ->nc<=N ->
 tile_done N nc+count<=panel_count N.
Proof.
 intros N nc count Hc Hnc HN.
 unfold tile_done,panel_count.
 pose proof (Z.div_mod (N-nc+15) 16 ltac:(lia)).
 pose proof (Z.mod_pos_bound (N-nc+15) 16 ltac:(lia)).
 pose proof (Z.div_mod (N+15) 16 ltac:(lia)).
 pose proof (Z.mod_pos_bound (N+15) 16 ltac:(lia));nia.
Qed.
Lemma kernel_capacity_bounds : forall mr N K Ps stride a w c,
 domain mr N K Ps stride ->capacity N K stride a w c ->
 0<K<18446744073709551615 /\
 0<rounded_depth K /\ panel_bytes K<=18446744073709551615 /\
 K+1<=18446744073709551615.
Proof.
 intros mr N K Ps stride a w c [Hm [HN [HK HD]]] [Ha [Hw [Hc [Hal [Hae [Hwe Hce]]]]]].
 pose proof (rounded_depth_covers K HK) as [[Hkr Hrk] Heven].
 assert (Hp:1<=panel_count N).
 { unfold panel_count;pose proof (Z.div_mod (N+15) 16 ltac:(lia));pose proof (Z.mod_pos_bound (N+15) 16 ltac:(lia));nia. }
 assert (Hb:0<panel_bytes K) by (unfold panel_bytes;lia).
 assert (Hlim:panel_bytes K<=18446744073709551615) by nia.
 unfold panel_bytes in Hlim;repeat split;nia.
Qed.
Print Assumptions tile_done_bounds.
Print Assumptions kernel_capacity_bounds.
