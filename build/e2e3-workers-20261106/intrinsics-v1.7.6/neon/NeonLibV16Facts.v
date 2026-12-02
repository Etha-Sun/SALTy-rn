(* v1.6 index and semantic reuse lemmas.  All lanes are unsigned bit patterns. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
Import ListNotations.
Local Open Scope Z_scope.

Lemma v16_mov_s16_alias : n_vmovq_n_s16 = n_vdupq_n_s16.
Proof. reflexivity. Qed.
Lemma v16_mov_u16_alias : n_vmovq_n_u16 = n_vdupq_n_u16.
Proof. reflexivity. Qed.
Lemma v16_mov_u32_alias : n_vmovq_n_u32 = n_vdupq_n_u32.
Proof. reflexivity. Qed.
Lemma v16_mov_u32_d_alias : n_vmov_n_u32 = n_vdup_n_u32.
Proof. reflexivity. Qed.
Lemma v16_add_s32_unsigned : n_vaddq_s32 = n_vaddq_u32.
Proof. reflexivity. Qed.
Lemma v16_and32_unsigned : n_vandq_u32 = n_vandq_s32.
Proof. reflexivity. Qed.
Lemma v16_orr32_unsigned : n_vorrq_u32 = n_vorrq_s32.
Proof. reflexivity. Qed.
Lemma v16_fma_lane_laneq : n_vfmaq_lane_f32 = n_vfmaq_laneq_f32.
Proof. reflexivity. Qed.
Lemma v16_fma_lane_relation : n_vfmaq_lane_f32_rel = n_vfmaq_laneq_f32_rel.
Proof. reflexivity. Qed.
Lemma v16_extract_lane : forall k X Y m j,
  0 <= j < k ->
  lane j (ngen k (fun i => if i+m <? k then lane (i+m) X else lane (i+m-k) Y)) =
  if j+m <? k then lane (j+m) X else lane (j+m-k) Y.
Proof. intros. unfold lane at 1. apply Znth_ngen; assumption. Qed.
Lemma v16_vext_u16_lane : forall X Y m j, 0 <= j < 4 ->
  lane j (n_vext_u16 X Y m) = if j+m <? 4 then lane (j+m) X else lane (j+m-4) Y.
Proof. intros. apply v16_extract_lane; assumption. Qed.
Lemma v16_vextq_s32_lane : forall X Y m j, 0 <= j < 4 ->
  lane j (n_vextq_s32 X Y m) = if j+m <? 4 then lane (j+m) X else lane (j+m-4) Y.
Proof. intros. apply v16_extract_lane; assumption. Qed.
Lemma v16_vextq_u32_lane : forall X Y m j, 0 <= j < 4 ->
  lane j (n_vextq_u32 X Y m) = if j+m <? 4 then lane (j+m) X else lane (j+m-4) Y.
Proof. intros. apply v16_extract_lane; assumption. Qed.
Lemma v16_vextq_f32_lane : forall X Y m j, 0 <= j < 4 ->
  lane j (n_vextq_f32 X Y m) = if j+m <? 4 then lane (j+m) X else lane (j+m-4) Y.
Proof. intros. apply v16_extract_lane; assumption. Qed.
Lemma v16_ld2_lane_cell : forall W X l j, 0 <= j < 4 ->
  lane j (n_vld2_lane_u32 W X l) = if j mod 2 =? l then w32 (lane (j/2) W) else lane j X.
Proof. intros. unfold n_vld2_lane_u32, lane at 1. apply Znth_ngen; assumption. Qed.
Lemma v16_ld2_lane_frame : forall W X l j, 0 <= j < 4 -> j mod 2 <> l ->
  lane j (n_vld2_lane_u32 W X l) = lane j X.
Proof. intros. rewrite v16_ld2_lane_cell by assumption. destruct (Z.eqb_spec (j mod 2) l); [contradiction | reflexivity]. Qed.
Lemma v16_ld1_lane_frame : forall W X l j, 0 <= j < 2 -> j <> l ->
  lane j (n_vld1_lane_u32 W X l) = lane j X.
Proof. intros. unfold n_vld1_lane_u32, lane at 1. rewrite Znth_ngen by assumption. destruct (Z.eqb_spec j l); [contradiction | reflexivity]. Qed.
Lemma v16_fma_lane_cell : forall A B V l j, 0 <= j < 4 ->
  lane j (n_vfmaq_lane_f32 A B V l) = nl_fma (lane j A) (lane j B) (lane l V).
Proof. intros. unfold n_vfmaq_lane_f32, lane at 1. rewrite Znth_ngen by assumption. reflexivity. Qed.
Lemma v16_qrdmulh_min : lane 0 (n_vqrdmulhq_s16 [32768] [32768]) = 32767.
Proof. vm_compute. reflexivity. Qed.
