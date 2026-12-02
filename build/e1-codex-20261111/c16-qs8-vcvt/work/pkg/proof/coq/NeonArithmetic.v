From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts NeonLibLengths.
From VektoRvv Require Import RvvModel.
Require Import QuantizedModel CvtModel.
Import ListNotations.
Local Open Scope Z_scope.

Require Import Arithmetic.

Lemma Forall_firstn_cvt : forall {A:Type} (P:A->Prop) n L,
 Forall P L -> Forall P (firstn n L).
Proof.
 intros A P n. induction n; destruct L; intros HF; simpl; auto.
 inversion HF; subst. constructor; auto.
Qed.
Lemma Forall_skipn_cvt : forall {A:Type} (P:A->Prop) n L,
 Forall P L -> Forall P (skipn n L).
Proof.
 intros A P n. induction n; destruct L; intros HF; simpl; auto.
 inversion HF; subst. auto.
Qed.
Lemma cvt_input_sublist : forall A lo hi, cvt_input A -> cvt_input (sublist lo hi A).
Proof.
 intros. unfold cvt_input, sublist in *. apply Forall_skipn_cvt. apply Forall_firstn_cvt. assumption.
Qed.

Lemma neon_lane_correct : forall W izp m ozp j,
 cvt_input W -> -128<=izp<=127 -> 0<=j<8 -> 8<=Zlength W ->
 NeonLib.lane j (neon_values (n_vld1_s8 W) izp m ozp) = cvt_bits izp m ozp (Znth j W 0).
Proof.
 intros W izp m ozp j HW Hz Hj HL.
 unfold neon_values, n_vqmovn_s16, n_vqaddq_s16, n_vqrdmulhq_s16,
  n_vshlq_n_s16, n_vsubw_s8, n_vdupq_n_s16, n_vld1_s8,
  map1, map2, rep, NeonLib.lane.
 repeat rewrite Znth_ngen by lia.
 rewrite (s16_w16 izp) by lia.
 pose proof (cvt_input_nth W j HW ltac:(lia)) as Hx.
 rewrite (s8_w8 (Znth j W 0)) by lia.
 reflexivity.
Qed.

Lemma neon_store_length : forall V, Zlength(n_vst1_s8 V)=8.
Proof. intros. unfold n_vst1_s8. apply Zlength_ngen. lia. Qed.
Lemma neon_store_correct : forall W izp m ozp,
 cvt_input W -> -128<=izp<=127 -> 8<=Zlength W ->
 n_vst1_s8 (neon_values (n_vld1_s8 W) izp m ozp) = cvt_values izp m ozp (sublist 0 8 W).
Proof.
 intros W izp m ozp HW Hz HL.
 apply (proj2 (list_eq_ext _ _ 0)). split.
 - rewrite neon_store_length, cvt_values_length, Zlength_sublist by lia. lia.
 - intros j Hj. rewrite neon_store_length in Hj.
   unfold n_vst1_s8. rewrite Znth_ngen by lia.
   rewrite neon_lane_correct by assumption.
   unfold cvt_values. rewrite Znth_map_Z by (rewrite Zlength_sublist by lia; lia).
   rewrite Znth_sublist0 by lia. reflexivity.
Qed.
