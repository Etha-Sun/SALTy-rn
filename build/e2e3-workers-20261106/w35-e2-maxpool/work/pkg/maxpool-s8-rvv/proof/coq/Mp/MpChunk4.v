(* MpChunk4: model-level lemmas of the later passes: lane values, output array re-assembly. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From VektoRvv Require Import RvvModel.
From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2 MpArr MpChunk MpChunk2 MpChunk3.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma accz_succ : forall sg T F fb K ioff istride step lo hi p ch t, 0 <= t ->
  mp_accz sg T F fb K ioff istride step lo hi p ch (t + 1) =
  mp_accn sg T F fb K ioff istride step hi p (t + 1) ch (mp_accz sg T F fb K ioff istride step lo hi p ch t).
Proof.
  intros sg T F fb K ioff istride step lo hi p ch t Ht.
  unfold mp_accz at 1. rewrite Z2Nat.inj_add by lia. change (Z.to_nat 1) with 1%nat.
  rewrite Nat.add_1_r.
  change (mp_acc sg T F fb K ioff istride step lo hi p ch (S (Z.to_nat t))) with
    (mp_accn sg T F fb K ioff istride step hi p (Z.of_nat (S (Z.to_nat t))) ch (mp_acc sg T F fb K ioff istride step lo hi p ch (Z.to_nat t))).
  replace (Z.of_nat (S (Z.to_nat t))) with (t + 1) by (rewrite Nat2Z.inj_succ, Z2Nat.id by lia; lia).
  unfold mp_accz. reflexivity.
Qed.

Lemma accz_succ' : forall sg T F fb K ioff istride step lo hi p ch t, 1 <= t ->
  mp_accz sg T F fb K ioff istride step lo hi p ch t =
  mp_accn sg T F fb K ioff istride step hi p t ch (mp_accz sg T F fb K ioff istride step lo hi p ch (t - 1)).
Proof.
  intros sg T F fb K ioff istride step lo hi p ch t Ht.
  pose proof (accz_succ sg T F fb K ioff istride step lo hi p ch (t - 1) ltac:(lia)) as H.
  replace (t - 1 + 1) with t in H by lia. exact H.
Qed.

Lemma mp_nv1_range : forall z, -128 <= mp_nv 1 z <= 127.
Proof. intros z. apply s8_range. Qed.

Lemma mp_tree_range : forall v, (forall j, -128 <= v j <= 127) -> -128 <= mp_tree v <= 127.
Proof.
  intros v H. unfold mp_tree.
  pose proof (H 0). pose proof (H 1). pose proof (H 2). pose proof (H 3). pose proof (H 4).
  pose proof (H 5). pose proof (H 6). pose proof (H 7). pose proof (H 8). lia.
Qed.

Lemma slot1_range : forall T F fb K ioff istride step p t j ch, -128 <= mp_slot 1 T F fb K ioff istride step p t j ch <= 127.
Proof. intros. unfold mp_slot, mp_byte. apply mp_nv1_range. Qed.

Lemma accz_range : forall T F fb K ioff istride step lo hi p ch t, -128 <= lo <= 127 -> -128 <= hi <= 127 -> 0 <= t ->
  -128 <= mp_accz 1 T F fb K ioff istride step lo hi p ch t <= 127.
Proof.
  intros T F fb K ioff istride step lo hi p ch t Hlo Hhi Ht.
  assert (Hn : forall n : nat, -128 <= mp_acc 1 T F fb K ioff istride step lo hi p ch n <= 127).
  { induction n as [|m IH].
    - simpl. unfold mp_acc0.
      pose proof (mp_tree_range (fun j => mp_slot 1 T F fb K ioff istride step p 0 j ch) (fun j => slot1_range T F fb K ioff istride step p 0 j ch)). lia.
    - simpl. unfold mp_accn.
      pose proof (mp_tree_range (fun j => mp_slot 1 T F fb K ioff istride step p (Z.pos (Pos.of_succ_nat m)) j ch) (fun j => slot1_range T F fb K ioff istride step p _ j ch)). lia. }
  unfold mp_accz. apply Hn.
Qed.

Lemma accz_s8 : forall T F fb K ioff istride step lo hi p ch t, -128 <= lo <= 127 -> -128 <= hi <= 127 -> 0 <= t ->
  s8 (mp_accz 1 T F fb K ioff istride step lo hi p ch t) = mp_accz 1 T F fb K ioff istride step lo hi p ch t.
Proof.
  intros. apply s8_in. apply accz_range; assumption.
Qed.

Lemma chunk_lane_model1 : forall T F Out fb K ioff istride step oinc C P p d n t lo0 hi0 V a0 a1 a2 a3 a4 a5 a6 a7 a8
  T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21 j,
  mp_ctx T F Out fb K ioff istride step oinc C P 0 ->
  0 <= p < P -> 0 <= d -> 0 <= j < n -> d + n <= C -> 1 <= t -> 9 * t < K ->
  Znth j V 0 = mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + j) (t - 1) ->
  a0 = mp_addr T ioff istride step p (mp_ent K t 0) + d - fb ->
  a1 = mp_addr T ioff istride step p (mp_ent K t 1) + d - fb ->
  a2 = mp_addr T ioff istride step p (mp_ent K t 2) + d - fb ->
  a3 = mp_addr T ioff istride step p (mp_ent K t 3) + d - fb ->
  a4 = mp_addr T ioff istride step p (mp_ent K t 4) + d - fb ->
  a5 = mp_addr T ioff istride step p (mp_ent K t 5) + d - fb ->
  a6 = mp_addr T ioff istride step p (mp_ent K t 6) + d - fb ->
  a7 = mp_addr T ioff istride step p (mp_ent K t 7) + d - fb ->
  a8 = mp_addr T ioff istride step p (mp_ent K t 8) + d - fb ->
  Znth j (chunk_vec1 n F V a0 a1 a2 a3 a4 a5 a6 a7 a8 (mp_nv 1 hi0) T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21) 0 =
  mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + j) t.
Proof.
  intros T F Out fb K ioff istride step oinc C P p d n t lo0 hi0 V a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21 j
    Hctx Hp Hd Hj Hdn Ht Htk HV H0 H1 H2 H3 H4 H5 H6 H7 H8.
  pose proof (ctx_K T F fb K ioff istride step oinc C P Out Hctx) as HK.
  assert (Hrow : forall k, 0 <= k <= 8 ->
            fb <= mp_addr T ioff istride step p (mp_ent K t k) /\ mp_addr T ioff istride step p (mp_ent K t k) + C <= fb + Zlength F).
  { intros k Hk. apply (rows_inst T F fb K ioff istride step oinc C P Out Hctx p); [lia|].
    apply (ent_range K t k HK); lia || (right; lia). }
  assert (Hr0 := Hrow 0 ltac:(lia)). assert (Hr1 := Hrow 1 ltac:(lia)). assert (Hr2 := Hrow 2 ltac:(lia)).
  assert (Hr3 := Hrow 3 ltac:(lia)). assert (Hr4 := Hrow 4 ltac:(lia)). assert (Hr5 := Hrow 5 ltac:(lia)).
  assert (Hr6 := Hrow 6 ltac:(lia)). assert (Hr7 := Hrow 7 ltac:(lia)). assert (Hr8 := Hrow 8 ltac:(lia)).
  rewrite chunk_lane1.
  - rewrite accz_succ' by lia. unfold mp_accn, mp_tree, mp_slot, mp_byte.
    rewrite HV.
    rewrite (accz_s8 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + j) (t - 1)) by (try apply mp_nv1_range; lia).
    change (mp_nv 1 hi0) with (s8 hi0). rewrite (s8_s8 hi0).
    subst a0 a1 a2 a3 a4 a5 a6 a7 a8.
    repeat match goal with |- context [Znth (mp_addr T ioff istride step p ?e + d - fb + j) F 0] =>
      replace (mp_addr T ioff istride step p e + d - fb + j) with (mp_addr T ioff istride step p e + (d + j) - fb) by lia end.
    reflexivity.
  - exact Hj.
  - intros a Ha. simpl in Ha.
    destruct Ha as [Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[Ha|Ha]]]]]]]]]; try contradiction; subst a; lia.
Qed.

(* the output side of one chunk step of a later pass *)
Lemma chunk_end1 : forall T F Out fb K ioff istride step oinc lo0 hi0 C P p d n t o outp V z a0 a1 a2 a3 a4 a5 a6 a7 a8
  T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21,
  mp_ctx T F Out fb K ioff istride step oinc C P 0 ->
  0 <= p < P -> 0 <= d -> 0 < n -> d + n <= C -> 1 <= t -> 9 * t < K -> z = 0 ->
  o = outp + (p * oinc + d) * sizeof_front_end_type FET_char ->
  V = sublist z n (sublist (p * oinc + d) (p * oinc + d + n) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d)) ->
  a0 = mp_addr T ioff istride step p (mp_ent K t 0) + d - fb ->
  a1 = mp_addr T ioff istride step p (mp_ent K t 1) + d - fb ->
  a2 = mp_addr T ioff istride step p (mp_ent K t 2) + d - fb ->
  a3 = mp_addr T ioff istride step p (mp_ent K t 3) + d - fb ->
  a4 = mp_addr T ioff istride step p (mp_ent K t 4) + d - fb ->
  a5 = mp_addr T ioff istride step p (mp_ent K t 5) + d - fb ->
  a6 = mp_addr T ioff istride step p (mp_ent K t 6) + d - fb ->
  a7 = mp_addr T ioff istride step p (mp_ent K t 7) + d - fb ->
  a8 = mp_addr T ioff istride step p (mp_ent K t 8) + d - fb ->
  CharArray.full o n (chunk_vec1 n F V a0 a1 a2 a3 a4 a5 a6 a7 a8 (mp_nv 1 hi0) T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21) **
  (CharArray.full outp (p * oinc + d) (sublist 0 (p * oinc + d) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d)) **
   CharArray.full (o + n * sizeof_front_end_type FET_char) (Zlength Out - (p * oinc + d) - n)
    (sublist (p * oinc + d + n) (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d)))
  |-- CharArray.full outp (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t (d + n)).
Proof.
  intros T F Out fb K ioff istride step oinc lo0 hi0 C P p d n t o outp V z a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21
    Hctx Hp Hd Hn Hdn Ht Htk Hz Ho HV H0 H1 H2 H3 H4 H5 H6 H7 H8.
  destruct (ctx_facts T F fb K ioff istride step oinc C P Out Hctx) as (HP & HC & Hoinc & HOut).
  pose proof (state_length 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C P Out Hctx p t d Hp ltac:(lia)) as HSL.
  rewrite (state_step 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C P Out Hctx p t d n Hp Hd ltac:(lia) Hdn).
  assert (Hpo : p * oinc <= (P - 1) * oinc) by nia.
  assert (Hpo0 : 0 <= p * oinc) by nia.
  assert (Hw : chunk_vec1 n F V a0 a1 a2 a3 a4 a5 a6 a7 a8 (mp_nv 1 hi0) T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21 =
               mp_gen n (fun k => mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + k) t)).
  { apply mp_list_ext.
    - unfold chunk_vec1. rewrite Zlength_vse_s8 by lia. rewrite mp_gen_length by lia. reflexivity.
    - intros j Hj. unfold chunk_vec1 in Hj. rewrite Zlength_vse_s8 in Hj by lia.
      rewrite mp_gen_nth by lia.
      eapply chunk_lane_model1; try eassumption; try lia.
      rewrite HV. subst z.
      rewrite Znth_sublist by lia.
      rewrite Znth_sublist by lia.
      replace (j + 0 + (p * oinc + d)) with (p * oinc + (d + j)) by lia.
      rewrite (state_prev 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C P Out Hctx p t d (d + j) Hp ltac:(lia) ltac:(lia) ltac:(lia)).
      reflexivity. }
  rewrite Hw.
  subst o.
  replace (outp + (p * oinc + d) * sizeof_front_end_type FET_char + n * sizeof_front_end_type FET_char)
    with (outp + (p * oinc + d + n) * sizeof_front_end_type FET_char) by ring.
  eapply derivable1_trans.
  2: { apply (char_uncarve outp (Zlength Out) (sublist 0 (p * oinc + d) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d))
               (mp_gen n (fun k => mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + k) t))
               (sublist (p * oinc + d + n) (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p t d))
               (p * oinc + d) n ltac:(lia) ltac:(lia) ltac:(lia)). }
  cancel.
  try (apply derivable1_sepcon_comm).
Qed.
