(* MpChunk2: the chunk step of the first pass (pass 0), s8: lanes of the vector body = the model, and the output-array entailment. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From VektoRvv Require Import RvvModel.
From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2 MpArr MpChunk.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma nv1 : forall z, mp_nv 1 z = s8 z.
Proof. reflexivity. Qed.

Lemma mp_accz0 : forall sg T F fb K io is st lo hi p ch,
  mp_accz sg T F fb K io is st lo hi p ch 0 = mp_acc0 sg T F fb K io is st lo hi p ch.
Proof. reflexivity. Qed.

Lemma chunk_lane_model0 : forall T F Out fb K ioff istride step oinc C P p d n lo0 hi0 a0 a1 a2 a3 a4 a5 a6 a7 a8
  T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 j,
  mp_ctx T F Out fb K ioff istride step oinc C P 0 ->
  0 <= p < P -> 0 <= d -> 0 <= j < n -> d + n <= C ->
  a0 = mp_addr T ioff istride step p (mp_ent K 0 0) + d - fb ->
  a1 = mp_addr T ioff istride step p (mp_ent K 0 1) + d - fb ->
  a2 = mp_addr T ioff istride step p (mp_ent K 0 2) + d - fb ->
  a3 = mp_addr T ioff istride step p (mp_ent K 0 3) + d - fb ->
  a4 = mp_addr T ioff istride step p (mp_ent K 0 4) + d - fb ->
  a5 = mp_addr T ioff istride step p (mp_ent K 0 5) + d - fb ->
  a6 = mp_addr T ioff istride step p (mp_ent K 0 6) + d - fb ->
  a7 = mp_addr T ioff istride step p (mp_ent K 0 7) + d - fb ->
  a8 = mp_addr T ioff istride step p (mp_ent K 0 8) + d - fb ->
  Znth j (chunk_vec n F a0 a1 a2 a3 a4 a5 a6 a7 a8 (mp_nv 1 lo0) (mp_nv 1 hi0) T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20) 0 =
  mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + j) 0.
Proof.
  intros T F Out fb K ioff istride step oinc C P p d n lo0 hi0 a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 j
    Hctx Hp Hd Hj Hdn H0 H1 H2 H3 H4 H5 H6 H7 H8.
  pose proof (ctx_K T F fb K ioff istride step oinc C P Out Hctx) as HK.
  assert (Hrow : forall k, 0 <= k <= 8 ->
            fb <= mp_addr T ioff istride step p (mp_ent K 0 k) /\ mp_addr T ioff istride step p (mp_ent K 0 k) + C <= fb + Zlength F).
  { intros k Hk. apply (rows_inst T F fb K ioff istride step oinc C P Out Hctx p); [lia|].
    apply (ent_range K 0 k HK); lia || (left; reflexivity). }
  assert (Hr0 := Hrow 0 ltac:(lia)). assert (Hr1 := Hrow 1 ltac:(lia)). assert (Hr2 := Hrow 2 ltac:(lia)).
  assert (Hr3 := Hrow 3 ltac:(lia)). assert (Hr4 := Hrow 4 ltac:(lia)). assert (Hr5 := Hrow 5 ltac:(lia)).
  assert (Hr6 := Hrow 6 ltac:(lia)). assert (Hr7 := Hrow 7 ltac:(lia)). assert (Hr8 := Hrow 8 ltac:(lia)).
  rewrite chunk_lane.
  - rewrite mp_accz0. unfold mp_acc0, mp_tree, mp_slot, mp_byte.
    change (mp_nv 1 lo0) with (s8 lo0). change (mp_nv 1 hi0) with (s8 hi0). rewrite (s8_s8 lo0), (s8_s8 hi0).
    subst a0 a1 a2 a3 a4 a5 a6 a7 a8.
    repeat match goal with |- context [Znth (mp_addr T ioff istride step p ?e + d - fb + j) F 0] =>
      replace (mp_addr T ioff istride step p e + d - fb + j) with (mp_addr T ioff istride step p e + (d + j) - fb) by lia end.
    reflexivity.
  - exact Hj.
  - intros a Ha. simpl in Ha.
    destruct Ha as [Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[Ha|Ha]]]]]]]]]; try contradiction; subst a; lia.
Qed.

(* the output side of one chunk step of pass 0: store the lane list, re-assemble the output array *)
Lemma chunk_end0 : forall T F Out fb K ioff istride step oinc lo0 hi0 C P p d n o outp a0 a1 a2 a3 a4 a5 a6 a7 a8
  T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20,
  mp_ctx T F Out fb K ioff istride step oinc C P 0 ->
  0 <= p < P -> 0 <= d -> 0 < n -> d + n <= C ->
  o = outp + (p * oinc + d) * sizeof_front_end_type FET_char ->
  a0 = mp_addr T ioff istride step p (mp_ent K 0 0) + d - fb ->
  a1 = mp_addr T ioff istride step p (mp_ent K 0 1) + d - fb ->
  a2 = mp_addr T ioff istride step p (mp_ent K 0 2) + d - fb ->
  a3 = mp_addr T ioff istride step p (mp_ent K 0 3) + d - fb ->
  a4 = mp_addr T ioff istride step p (mp_ent K 0 4) + d - fb ->
  a5 = mp_addr T ioff istride step p (mp_ent K 0 5) + d - fb ->
  a6 = mp_addr T ioff istride step p (mp_ent K 0 6) + d - fb ->
  a7 = mp_addr T ioff istride step p (mp_ent K 0 7) + d - fb ->
  a8 = mp_addr T ioff istride step p (mp_ent K 0 8) + d - fb ->
  CharArray.full o n (chunk_vec n F a0 a1 a2 a3 a4 a5 a6 a7 a8 (mp_nv 1 lo0) (mp_nv 1 hi0) T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20) **
  (CharArray.full outp (p * oinc + d) (sublist 0 (p * oinc + d) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p 0 d)) **
   CharArray.full (o + n * sizeof_front_end_type FET_char) (Zlength Out - (p * oinc + d) - n)
    (sublist (p * oinc + d + n) (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p 0 d)))
  |-- CharArray.full outp (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p 0 (d + n)).
Proof.
  intros T F Out fb K ioff istride step oinc lo0 hi0 C P p d n o outp a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20
    Hctx Hp Hd Hn Hdn Ho H0 H1 H2 H3 H4 H5 H6 H7 H8.
  destruct (ctx_facts T F fb K ioff istride step oinc C P Out Hctx) as (HP & HC & Hoinc & HOut).
  pose proof (state_length 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C P Out Hctx p 0 d Hp ltac:(lia)) as HSL.
  rewrite (state_step 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C P Out Hctx p 0 d n Hp Hd ltac:(lia) Hdn).
  assert (Hw : chunk_vec n F a0 a1 a2 a3 a4 a5 a6 a7 a8 (mp_nv 1 lo0) (mp_nv 1 hi0) T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 =
               mp_gen n (fun k => mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + k) 0)).
  { apply mp_list_ext.
    - unfold chunk_vec. rewrite Zlength_vse_s8 by lia. rewrite mp_gen_length by lia. reflexivity.
    - intros j Hj. unfold chunk_vec in Hj. rewrite Zlength_vse_s8 in Hj by lia.
      rewrite mp_gen_nth by lia.
      eapply chunk_lane_model0; eauto; lia. }
  rewrite Hw.
  assert (Hpo : p * oinc <= (P - 1) * oinc) by nia.
  assert (Hpo0 : 0 <= p * oinc) by nia.
  subst o.
  replace (outp + (p * oinc + d) * sizeof_front_end_type FET_char + n * sizeof_front_end_type FET_char)
    with (outp + (p * oinc + d + n) * sizeof_front_end_type FET_char) by ring.
  eapply derivable1_trans.
  2: { apply (char_uncarve outp (Zlength Out) (sublist 0 (p * oinc + d) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p 0 d))
               (mp_gen n (fun k => mp_accz 1 T F fb K ioff istride step (mp_nv 1 lo0) (mp_nv 1 hi0) p (d + k) 0))
               (sublist (p * oinc + d + n) (Zlength Out) (mp_state 1 T F fb K ioff istride step oinc (mp_nv 1 lo0) (mp_nv 1 hi0) C Out p 0 d))
               (p * oinc + d) n ltac:(lia) ltac:(lia) ltac:(lia)). }
  cancel.
  try (apply derivable1_sepcon_comm).
Qed.
