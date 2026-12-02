From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C30 Require Import Spec.
Import ListNotations.
Local Open Scope Z_scope.
Definition c30_neon16 lo hi k L :=
 n_vst1q_u8 (n_vminq_u8 (n_vmaxq_u8 (n_vld1q_u8 (win_get k 16 L)) (n_vdupq_n_u8 lo)) (n_vdupq_n_u8 hi)).
Definition c30_neon8 lo hi k L :=
 n_vmax_u8 (n_vmin_u8 (n_vld1_u8 (win_get k 8 L)) (n_vget_low_u8 (n_vdupq_n_u8 hi))) (n_vget_low_u8 (n_vdupq_n_u8 lo)).
Lemma c30_order : forall x lo hi, lo<=hi -> Z.max (Z.min x hi) lo = c30_clamp lo hi x.
Proof.
 intros; unfold c30_clamp.
 destruct (Z_le_dec x lo).
 - rewrite Z.min_l, Z.max_r, Z.max_l, Z.min_r by lia;reflexivity.
 - destruct (Z_le_dec x hi).
   + rewrite Z.min_l, Z.max_l, Z.max_r, Z.min_r by lia;reflexivity.
   + rewrite Z.min_r, Z.max_l, Z.max_r, Z.min_l by lia;reflexivity.
Qed.
Lemma c30_neon16_correct : forall lo hi k L,
 0<=lo<=hi -> hi<=255 -> 0<=k -> k+16<=Zlength L -> c30_bytes L ->
 c30_neon16 lo hi k L = vgen 16 (fun j => c30_clamp lo hi (Znth (j+k) L 0)).
Proof.
 intros lo hi k L Hlo Hhi Hk HL HB.
 apply (proj2 (list_eq_ext _ _ 0));split.
 - unfold c30_neon16,n_vst1q_u8;rewrite Zlength_ngen, Zlength_vgen by lia;reflexivity.
 - intros j Hj. unfold c30_neon16,n_vst1q_u8 in *.
   rewrite Zlength_ngen in Hj by lia.
   unfold lane. rewrite Znth_ngen, Znth_vgen by lia.
   unfold n_vminq_u8,map2,lane. rewrite Znth_ngen by lia.
   unfold n_vmaxq_u8,map2,lane. rewrite Znth_ngen by lia.
   unfold n_vld1q_u8,n_vld1q_s8,n_vdupq_n_u8,rep,lane.
   rewrite !Znth_ngen by lia.
   unfold win_get. rewrite Znth_sublist by lia.
   pose proof (c30_get_range L (j+k) HB ltac:(lia)) as HR.
   unfold w8,nl_umin,nl_umax,c30_clamp.
   rewrite !Z.mod_small by lia.
   rewrite Z.max_comm,Z.min_comm;reflexivity.
Qed.
Lemma c30_neon8_correct : forall lo hi k L,
 0<=lo<=hi -> hi<=255 -> 0<=k -> k+8<=Zlength L -> c30_bytes L ->
 c30_neon8 lo hi k L = vgen 8 (fun j => c30_clamp lo hi (Znth (j+k) L 0)).
Proof.
 intros lo hi k L Hlo Hhi Hk HL HB.
 apply (proj2 (list_eq_ext _ _ 0));split.
 - unfold c30_neon8,n_vmax_u8,map2;rewrite Zlength_ngen, Zlength_vgen by lia;reflexivity.
 - intros j Hj. unfold c30_neon8,n_vmax_u8,map2 in *.
   rewrite Zlength_ngen in Hj by lia.
   rewrite Znth_ngen, Znth_vgen by lia.
   unfold n_vmin_u8,map2,lane. rewrite Znth_ngen by lia.
   unfold n_vld1_u8,n_vld1_s8,n_vget_low_u8,n_vget_low_s8,n_vdupq_n_u8,rep,lane.
   rewrite !Znth_ngen by lia.
   unfold win_get. rewrite Znth_sublist by lia.
   pose proof (c30_get_range L (j+k) HB ltac:(lia)) as HR.
   unfold w8,nl_umin,nl_umax. rewrite !Z.mod_small by lia.
   apply c30_order;lia.
Qed.
Lemma c30_lowmod_div : forall B d e, 0<d -> 0<e ->
 ((B mod (d*(256*e)))/d) mod 256 = (B/d) mod 256.
Proof.
 intros B d e Hd He.
 rewrite Z.rem_mul_r by lia.
 replace (B mod d + d*((B/d) mod (256*e))) with (B mod d + ((B/d) mod (256*e))*d) by ring.
 rewrite Z.div_add by lia.
 rewrite Z.div_small by (apply Z.mod_pos_bound;lia).
 rewrite Z.add_0_l.
 rewrite Z.rem_mul_r by lia.
 replace ((B/d) mod 256 + 256*((B/d/256) mod e)) with ((B/d) mod 256 + ((B/d/256) mod e)*256) by ring.
 rewrite Z.mod_add, Z.mod_mod by lia;reflexivity.
Qed.
Lemma c30_mod32_byte : forall B j, 0<=j<4 ->
 ((B mod 4294967296)/2^(8*j)) mod 256 = (B/2^(8*j)) mod 256.
Proof.
 intros B j H. assert(j=0 \/ j=1 \/ j=2 \/ j=3) by lia.
 destruct H0 as [E|[E|[E|E]]];subst j.
 - exact (c30_lowmod_div B 1 16777216 ltac:(lia) ltac:(lia)).
 - exact (c30_lowmod_div B 256 65536 ltac:(lia) ltac:(lia)).
 - exact (c30_lowmod_div B 65536 256 ltac:(lia) ltac:(lia)).
 - exact (c30_lowmod_div B 16777216 1 ltac:(lia) ltac:(lia)).
Qed.
Lemma c30_mod16_byte : forall B j, 0<=j<2 ->
 ((B mod 65536)/2^(8*j)) mod 256 = (B/2^(8*j)) mod 256.
Proof.
 intros B j H. assert(j=0 \/ j=1) by lia.
 destruct H0 as [E|E];subst j.
 - exact (c30_lowmod_div B 1 256 ltac:(lia) ltac:(lia)).
 - exact (c30_lowmod_div B 256 1 ltac:(lia) ltac:(lia)).
Qed.

Lemma c30_store32 : forall A, Zlength A=8 -> c30_bytes A ->
 n_vst1_lane_u32 (n_vreinterpret_u32_u8 A) 0 = sublist 0 4 A.
Proof.
 intros A HA HB.
 apply (proj2 (list_eq_ext _ _ 0));split.
 - unfold n_vst1_lane_u32,bytes_of. rewrite Zlength_ngen, Zlength_sublist by lia;lia.
 - intros j Hj. unfold n_vst1_lane_u32,bytes_of in *.
   rewrite Zlength_ngen in Hj by lia.
   rewrite Znth_ngen,Znth_sublist0 by lia.
   unfold n_vreinterpret_u32_u8,regcast,regsplit,lane.
   rewrite Znth_ngen by lia.
   rewrite Z.mul_0_r,Z.pow_0_r,Z.div_1_r.
   change (((regbits 8 A mod 4294967296) / 2^(8*j)) mod 256 = Znth j A 0).
   rewrite c30_mod32_byte by lia.
   symmetry. apply regbits_lane;try lia.
   unfold c30_bytes in HB. eapply Forall_impl;[|exact HB]. cbn;intros;lia.
Qed.

Lemma c30_store16 : forall A, Zlength A=8 -> c30_bytes A ->
 n_vst1_lane_u16 (n_vreinterpret_u16_u8 A) 0 = sublist 0 2 A.
Proof.
 intros A HA HB.
 apply (proj2 (list_eq_ext _ _ 0));split.
 - unfold n_vst1_lane_u16,bytes_of. rewrite Zlength_ngen, Zlength_sublist by lia;lia.
 - intros j Hj. unfold n_vst1_lane_u16,bytes_of in *.
   rewrite Zlength_ngen in Hj by lia.
   rewrite Znth_ngen,Znth_sublist0 by lia.
   unfold n_vreinterpret_u16_u8,regcast,regsplit,lane.
   rewrite Znth_ngen by lia.
   rewrite Z.mul_0_r,Z.pow_0_r,Z.div_1_r.
   change (((regbits 8 A mod 65536) / 2^(8*j)) mod 256 = Znth j A 0).
   rewrite c30_mod16_byte by lia.
   symmetry. apply regbits_lane;try lia.
   unfold c30_bytes in HB. eapply Forall_impl;[|exact HB]. cbn;intros;lia.
Qed.
Lemma c30_clamp_range : forall lo hi x, 0<=lo<=hi -> hi<=255 -> 0<=c30_clamp lo hi x<=255.
Proof.
 intros lo hi x Hlo Hhi;unfold c30_clamp.
 pose proof (Z.le_max_l lo x). pose proof (Z.le_min_l hi (Z.max lo x)).
 split;[apply Z.min_glb;lia|lia].
Qed.
Lemma c30_vgen_bytes : forall n F, (forall j, 0<=F j<=255) -> c30_bytes (vgen n F).
Proof.
 intros n F HF. unfold c30_bytes,vgen. apply Forall_forall;intros x Hx.
 apply in_map_iff in Hx. destruct Hx as [j [<- HJ]]. apply HF.
Qed.
Lemma c30_take_gen : forall n m (F : Z -> Z), 0<=n<=m ->
 sublist 0 n (vgen m F) = vgen n F.
Proof.
 intros. apply (proj2 (list_eq_ext _ _ 0));split.
 - rewrite Zlength_sublist,Zlength_vgen by (rewrite ?Zlength_vgen by lia;lia);lia.
 - intros j HJ. rewrite Zlength_sublist in HJ by (rewrite ?Zlength_vgen by lia;lia).
   rewrite Znth_sublist0, !Znth_vgen by lia;reflexivity.
Qed.
Lemma c30_ext_gen : forall F s, 0<=s<8 ->
 n_vext_u8 (vgen 8 F) (vgen 8 F) s =
 vgen 8 (fun j => if j+s <? 8 then F(j+s) else F(j+s-8)).
Proof.
 intros. unfold n_vext_u8,n_vext_s8.
 apply (proj2 (list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j HJ. rewrite Zlength_ngen in HJ by lia.
   rewrite Znth_ngen, Znth_vgen by lia. unfold lane.
   destruct (j+s <?8) eqn:E;[apply Z.ltb_lt in E|apply Z.ltb_ge in E];
   rewrite Znth_vgen by lia;reflexivity.
Qed.
Lemma c30_store8_gen : forall F, n_vst1_u8 (vgen 8 F) = vgen 8 F.
Proof.
 intros. unfold n_vst1_u8.
 apply (proj2 (list_eq_ext _ _ 0));split.
 - rewrite Zlength_ngen,Zlength_vgen by lia;reflexivity.
 - intros j HJ. rewrite Zlength_ngen in HJ by lia.
   unfold lane;rewrite Znth_ngen,!Znth_vgen by lia;reflexivity.
Qed.
Lemma c30_store1_gen : forall F, n_vst1_lane_u8 (vgen 8 F) 0 = vgen 1 F.
Proof. intros;unfold n_vst1_lane_u8,lane;rewrite Znth_vgen by lia;reflexivity. Qed.
Lemma c30_store32_gen : forall F, (forall j, 0<=F j<=255) ->
 n_vst1_lane_u32 (n_vreinterpret_u32_u8 (vgen 8 F)) 0 = vgen 4 F.
Proof.
 intros;rewrite c30_store32 by (rewrite ?Zlength_vgen by lia;try apply c30_vgen_bytes;assumption||lia).
 apply c30_take_gen;lia.
Qed.
Lemma c30_store16_gen : forall F, (forall j, 0<=F j<=255) ->
 n_vst1_lane_u16 (n_vreinterpret_u16_u8 (vgen 8 F)) 0 = vgen 2 F.
Proof.
 intros;rewrite c30_store16 by (rewrite ?Zlength_vgen by lia;try apply c30_vgen_bytes;assumption||lia).
 apply c30_take_gen;lia.
Qed.
