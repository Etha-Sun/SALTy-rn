(* Generalize the checked InputBroadcast lemmas: Znth_sublist handles defaults beyond the list. No memory-access claim or new precondition. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C03Gemm Require Import GemmModel VectorModel.
Local Open Scope Z_scope.

Lemma loaded_pair_lane_total : forall (A:list fp32) d j,
 0<=d ->0<=j<2 ->
 lane j (n_vld1_f32(win_get d 2 A))=ibits A (d+j).
Proof.
 intros A d j Hd Hj.
 unfold lane,n_vld1_f32. rewrite Znth_ngen by assumption.
 unfold win_get,ibits. rewrite Znth_sublist by lia.
 replace(j+d) with(d+j) by ring. reflexivity.
Qed.

Theorem loaded_pair_broadcast_total : forall (A:list fp32) d l,
 0<=d ->0<=l<2 ->
 broadcast (n_vdupq_lane_f32(n_vld1_f32(win_get d 2 A)) l) (ibits A (d+l)).
Proof.
 intros A d l Hd Hl. split.
 - unfold n_vdupq_lane_f32,rep. apply Zlength_ngen;lia.
 - intros j Hj. unfold n_vdupq_lane_f32,rep,lane at 1.
   rewrite Znth_ngen by assumption. apply loaded_pair_lane_total;assumption.
Qed.

Theorem loaded_single_broadcast_total : forall (A:list fp32) d,
 0<=d ->
 broadcast (n_vld1q_dup_f32(win_get d 1 A)) (ibits A d).
Proof.
 intros A d Hd. split.
 - unfold n_vld1q_dup_f32,rep. apply Zlength_ngen;lia.
 - intros j Hj. unfold n_vld1q_dup_f32,rep,lane.
   rewrite Znth_ngen by assumption. unfold win_get,ibits.
   rewrite Znth_sublist by lia. replace(0+d) with d by ring. reflexivity.
Qed.
Set Printing All.
Print Assumptions loaded_pair_lane_total.
Print Assumptions loaded_pair_broadcast_total.
Print Assumptions loaded_single_broadcast_total.
