From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts NeonLibLengths.
From C34 Require Import NeonLane.
Import ListNotations.
Local Open Scope Z_scope.
Definition neon_cvt_vec (high : bool) zp W :=
 let H := n_vreinterpretq_s16_u16 (n_vaddw_u8 (n_vreinterpretq_u16_s16 (n_vdupq_n_s16 (-zp))) (n_vld1_u8 W)) in
 n_vcvtq_f32_s32 (n_vmovl_s16 (if high then n_vget_high_s16 H else n_vget_low_s16 H)).
Definition neon_chunk k n X zp sc Y := Zlength Y = n /\ forall j, 0 <= j < n ->
 exists swap, Znth j Y (of32 0) = of32 (cvt_neon_lane swap (Znth (k+j) X 0) zp sc).
Lemma neon_cvt_vec_lane : forall high zp X k j,
 0 <= k -> k+8 <= Zlength X -> 0 <= j < 4 ->
 lane j (neon_cvt_vec high zp (win_get k 8 X)) =
 nl_scvtf (w32 (cvt_neon_int (Znth (k+j+(if high then 4 else 0)) X 0) zp)).
Proof.
 intros high zp X k j Hk HX Hj. destruct high;
 unfold neon_cvt_vec, n_vcvtq_f32_s32, n_vmovl_s16,
 n_vget_high_s16, n_vget_low_s16, n_vreinterpretq_s16_u16, n_vaddw_u8, n_vreinterpretq_u16_s16, n_vdupq_n_s16, n_vld1_u8, n_vld1_s8,
 map1, map2, rep, lane; cbn beta iota zeta;
 repeat rewrite Znth_ngen by lia;
 unfold win_get; rewrite Znth_sublist by lia;
 unfold nl_movl_s16, cvt_neon_int;
 unfold w16; repeat rewrite Z.mod_mod by lia; fold w16;
 replace (j + 4 + k) with (k + j + 4) by ring;
 replace (j + k) with (k + j + 0) by ring; reflexivity.
Qed.
Lemma neon_block_chunk : forall high zp sc k X R,
 0 <= k -> k+8 <= Zlength X ->
 n_vmulq_f32_rel (neon_cvt_vec high zp (win_get k 8 X)) (n_vdupq_n_f32 sc) R ->
 neon_chunk (k+(if high then 4 else 0)) 4 X zp sc (n_vst1q_f32 R).
Proof.
 intros high zp sc k X R Hk HX HR. split.
 - unfold n_vst1q_f32; apply Zlength_ngen; lia.
 - intros j Hj. apply n_vmulq_f32_rel_iff in HR.
   destruct HR as [HR|HR]; subst R; [exists false|exists true];
   unfold n_vst1q_f32, n_vmulq_f32, map2, n_vdupq_n_f32, rep;
   rewrite Znth_ngen by lia; unfold lane;
   repeat rewrite Znth_ngen by lia;
   change (Znth j (neon_cvt_vec high zp (win_get k 8 X)) 0) with (lane j (neon_cvt_vec high zp (win_get k 8 X)));
   rewrite neon_cvt_vec_lane by assumption;
   unfold cvt_neon_lane; replace (k+j+(if high then 4 else 0)) with (k+(if high then 4 else 0)+j) by lia;
   reflexivity.
Qed.
Lemma neon_values_append : forall k n X zp sc Y B,
 0 <= k -> 0 <= n -> cvt_neon_rel k X zp sc Y -> neon_chunk k n X zp sc B ->
 cvt_neon_rel (k+n) X zp sc (Y++B).
Proof.
 intros k n X zp sc Y B Hk Hn [HY HP] [HB HQ]. split.
 - rewrite Zlength_app, HY, HB. lia.
 - intros j Hj. destruct (Z_lt_dec j k).
   + rewrite app_Znth1 by lia. apply HP; lia.
   + rewrite app_Znth2 by lia. rewrite HY. specialize (HQ (j-k) ltac:(lia)).
     replace (k+(j-k)) with j in HQ by lia. exact HQ.
Qed.
Lemma neon_chunk_slice : forall k l n X zp sc Y,
 0 <= l -> 0 <= n -> l+n <= 4 -> neon_chunk k 4 X zp sc Y ->
 neon_chunk (k+l) n X zp sc (sublist l (l+n) Y).
Proof.
 intros k l n X zp sc Y Hl Hn H4 [HY HP]. split.
 - rewrite Zlength_sublist by lia; lia.
 - intros j Hj. rewrite Znth_sublist by lia.
   specialize (HP (j+l) ltac:(lia)). replace (k+(j+l)) with (k+l+j) in HP by lia. exact HP.
Qed.
Lemma store_low_slice : forall V,
 n_vst1_f32 (n_vget_low_f32 V) = sublist 0 2 (n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_high_slice : forall V,
 n_vst1_f32 (n_vget_high_f32 V) = sublist 2 4 (n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_lane_low_slice : forall V,
 n_vst1_lane_f32 (n_vget_low_f32 V) 0 = sublist 0 1 (n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_lane_high_slice : forall V,
 n_vst1_lane_f32 (n_vget_high_f32 V) 0 = sublist 2 3 (n_vst1q_f32 V).
Proof. reflexivity. Qed.
Print Assumptions neon_block_chunk.
Print Assumptions neon_values_append.
