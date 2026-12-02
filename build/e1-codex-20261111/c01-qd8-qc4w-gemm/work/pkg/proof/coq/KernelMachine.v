From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import IntLib.
Require Export KernelArithmetic KernelStep.
Local Open Scope Z_scope.
Lemma u64_small : forall n,0<=n<=18446744073709551615 ->
 unsigned_last_nbits n 64=n.
Proof. intros;unfold unsigned_last_nbits;change (n mod 18446744073709551616=n);apply Z.mod_small;lia. Qed.
Lemma rounded_mask : forall K,0<=K<18446744073709551615 ->
 Z.land (K+1) (unsigned_last_nbits (Z.lnot 1) 64)=rounded_depth K.
Proof.
 intros K HK;replace (unsigned_last_nbits (Z.lnot 1) 64) with 18446744073709551614 by (vm_compute;reflexivity).
 apply finite_mask_rounding;assumption.
Qed.
Lemma rounded_depth_positive : forall K,0<K ->2<=rounded_depth K.
Proof.
 intros K HK;pose proof(rounded_depth_covers K HK) as [[Hlo Hhi] HE].
 pose proof(Z.div_mod (rounded_depth K) 2 ltac:(lia));lia.
Qed.
Lemma input_extent_covers : forall K,rounded_depth K<=a_extent K.
Proof.
 intro K;unfold a_extent.
 pose proof(Z.div_mod (rounded_depth K+7) 8 ltac:(lia)).
 pose proof(Z.mod_pos_bound (rounded_depth K+7) 8 ltac:(lia));lia.
Qed.
Lemma input_pair_bound : forall K d,
 0<K ->0<=d<rounded_depth K ->d mod 2=0 ->d+2<=a_extent K.
Proof.
 intros K d HK Hd HE.
 pose proof(rounded_depth_covers K HK) as [_ EK].
 pose proof(Z.div_mod (rounded_depth K) 2 ltac:(lia)).
 pose proof(Z.div_mod d 2 ltac:(lia)).
 pose proof(input_extent_covers K);lia.
Qed.
Lemma tile_done_step : forall N nc count,
 tile_done N (nc-16*count)=tile_done N nc+count.
Proof.
 intros;unfold tile_done.
 replace (N-(nc-16*count)+15) with (N-nc+15+count*16) by ring.
 rewrite Z.div_add by lia;reflexivity.
Qed.
Lemma tile_done_finished : forall N,tile_done N 0=panel_count N.
Proof. intros;unfold tile_done,panel_count;rewrite Z.sub_0_r;reflexivity. Qed.
Lemma tile_done_exact : forall N nc,
 (N-nc) mod 16=0 ->16*tile_done N nc=N-nc.
Proof.
 intros N nc HE;unfold tile_done.
 pose proof(Z.div_mod (N-nc) 16 ltac:(lia)) as HD.
 replace (N-nc+15) with (15+((N-nc)/16)*16) by lia.
 rewrite Z.div_add by lia;change (16*(0+(N-nc)/16)=N-nc);lia.
Qed.
Lemma prefetch_read_bound : forall K d,
 2<=K ->K mod 2=0 ->0<=d<K ->d mod 2=0 ->d+2<K ->
 weight_cursor K d+16<=8*K.
Proof.
 intros K d HK EK Hd Ed Hlt.
 destruct(prefetch_step K d HK EK Hd Ed) as [_ [HS _]].
 destruct(HS Hlt) as [_ HC].
 pose proof(cursor_within_weights K (d+2) HK ltac:(lia));lia.
Qed.
Print Assumptions rounded_mask.
Print Assumptions input_pair_bound.
Print Assumptions tile_done_step.
Print Assumptions prefetch_read_bound.

Lemma min_vf_apply : forall cap avl,
 0<=avl<=cap ->VektoRvv.RvvModel.vsl_app (min_vf cap) avl=avl.
Proof. intros;unfold VektoRvv.RvvModel.vsl_app,min_vf;apply Z.min_r;lia. Qed.
Print Assumptions min_vf_apply.
