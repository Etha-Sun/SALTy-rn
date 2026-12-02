(* MpChunkU2: u8 model-level lemmas (first pass and later passes): lane values and output re-assembly. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From VektoRvv Require Import RvvModel.
From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2 MpArr MpChunk MpChunk2 MpChunk3 MpChunk4 MpChunkU.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma nv0_in : forall z, 0 <= z < 256 -> mp_nv 0 z = z.
Proof. intros z H. unfold mp_nv. simpl. unfold mp_u8. apply Z.mod_small. lia. Qed.

Lemma nv0_u8 : forall z, mp_nv 0 z = u8 z.
Proof. reflexivity. Qed.

Lemma mp_nv0_range : forall z, 0 <= mp_nv 0 z <= 255.
Proof. intros z. rewrite nv0_u8. pose proof (u8_range z). lia. Qed.

Lemma slot0_range : forall T F fb K ioff istride step p t j ch, 0 <= mp_slot 0 T F fb K ioff istride step p t j ch <= 255.
Proof. intros. unfold mp_slot, mp_byte. apply mp_nv0_range. Qed.

Lemma mp_tree_range_u : forall v, (forall j, 0 <= v j <= 255) -> 0 <= mp_tree v <= 255.
Proof.
  intros v H. unfold mp_tree.
  pose proof (H 0). pose proof (H 1). pose proof (H 2). pose proof (H 3). pose proof (H 4).
  pose proof (H 5). pose proof (H 6). pose proof (H 7). pose proof (H 8). lia.
Qed.

Lemma accz_range_u : forall T F fb K ioff istride step lo hi p ch t, 0 <= lo <= 255 -> 0 <= hi <= 255 -> 0 <= t ->
  0 <= mp_accz 0 T F fb K ioff istride step lo hi p ch t <= 255.
Proof.
  intros T F fb K ioff istride step lo hi p ch t Hlo Hhi Ht.
  assert (Hn : forall n : nat, 0 <= mp_acc 0 T F fb K ioff istride step lo hi p ch n <= 255).
  { induction n as [|m IH].
    - simpl. unfold mp_acc0.
      pose proof (mp_tree_range_u (fun j => mp_slot 0 T F fb K ioff istride step p 0 j ch) (fun j => slot0_range T F fb K ioff istride step p 0 j ch)). lia.
    - simpl. unfold mp_accn.
      pose proof (mp_tree_range_u (fun j => mp_slot 0 T F fb K ioff istride step p (Z.pos (Pos.of_succ_nat m)) j ch) (fun j => slot0_range T F fb K ioff istride step p _ j ch)). lia. }
  unfold mp_accz. apply Hn.
Qed.

Lemma chunk_lane_model0u : forall T F Out fb K ioff istride step oinc C P p d n lo0 hi0 a0 a1 a2 a3 a4 a5 a6 a7 a8
  T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 j,
  mp_ctx T F Out fb K ioff istride step oinc C P 0 -> Forall (fun x => 0 <= x < 256) F ->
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
  Znth j (chunk_vecu n F a0 a1 a2 a3 a4 a5 a6 a7 a8 (mp_nv 0 lo0) (mp_nv 0 hi0) T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20) 0 =
  mp_accz 0 T F fb K ioff istride step (mp_nv 0 lo0) (mp_nv 0 hi0) p (d + j) 0.
Proof.
  intros T F Out fb K ioff istride step oinc C P p d n lo0 hi0 a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 j
    Hctx HF Hp Hd Hj Hdn H0 H1 H2 H3 H4 H5 H6 H7 H8.
  pose proof (ctx_K T F fb K ioff istride step oinc C P Out Hctx) as HK.
  assert (Hrow : forall k, 0 <= k <= 8 ->
            fb <= mp_addr T ioff istride step p (mp_ent K 0 k) /\ mp_addr T ioff istride step p (mp_ent K 0 k) + C <= fb + Zlength F).
  { intros k Hk. apply (rows_inst T F fb K ioff istride step oinc C P Out Hctx p); [lia|].
    apply (ent_range K 0 k HK); lia || (left; reflexivity). }
  assert (Hr0 := Hrow 0 ltac:(lia)). assert (Hr1 := Hrow 1 ltac:(lia)). assert (Hr2 := Hrow 2 ltac:(lia)).
  assert (Hr3 := Hrow 3 ltac:(lia)). assert (Hr4 := Hrow 4 ltac:(lia)). assert (Hr5 := Hrow 5 ltac:(lia)).
  assert (Hr6 := Hrow 6 ltac:(lia)). assert (Hr7 := Hrow 7 ltac:(lia)). assert (Hr8 := Hrow 8 ltac:(lia)).
  assert (Hrg : forall i, 0 <= i < Zlength F -> 0 <= Znth i F 0 < 256) by (intros i Hi; exact (Forall_Znth_L (fun x => 0 <= x < 256) F i HF Hi)).
  rewrite chunk_laneu.
  - rewrite mp_accz0. unfold mp_acc0, mp_tree, mp_slot, mp_byte.
    subst a0 a1 a2 a3 a4 a5 a6 a7 a8.
    repeat match goal with |- context [Znth (mp_addr T ioff istride step p ?e + d - fb + j) F 0] =>
      replace (mp_addr T ioff istride step p e + d - fb + j) with (mp_addr T ioff istride step p e + (d + j) - fb) by lia end.
    repeat match goal with |- context [mp_nv 0 (Znth ?i F 0)] =>
      rewrite (nv0_in (Znth i F 0)) by (apply Hrg; lia) end.
    change (mp_nv 0 lo0) with (u8 lo0). change (mp_nv 0 hi0) with (u8 hi0).
    rewrite (u8_u8 lo0), (u8_u8 hi0).
    match goal with |- context [u8 (Z.max (Z.max (Z.max ?x2 ?x3) (Z.max ?x4 ?x5)) (Z.max (Z.max (Z.max ?x0 ?x1) ?x8) (Z.max ?x6 ?x7)))] =>
      rewrite (u8_in (Z.max (Z.max (Z.max x2 x3) (Z.max x4 x5)) (Z.max (Z.max (Z.max x0 x1) x8) (Z.max x6 x7))))
    end.
    + reflexivity.
    + pose proof (Hrg (mp_addr T ioff istride step p (mp_ent K 0 0) + (d + j) - fb) ltac:(lia)) as G0.
      pose proof (Hrg (mp_addr T ioff istride step p (mp_ent K 0 1) + (d + j) - fb) ltac:(lia)) as G1.
      pose proof (Hrg (mp_addr T ioff istride step p (mp_ent K 0 2) + (d + j) - fb) ltac:(lia)) as G2.
      pose proof (Hrg (mp_addr T ioff istride step p (mp_ent K 0 3) + (d + j) - fb) ltac:(lia)) as G3.
      pose proof (Hrg (mp_addr T ioff istride step p (mp_ent K 0 4) + (d + j) - fb) ltac:(lia)) as G4.
      pose proof (Hrg (mp_addr T ioff istride step p (mp_ent K 0 5) + (d + j) - fb) ltac:(lia)) as G5.
      pose proof (Hrg (mp_addr T ioff istride step p (mp_ent K 0 6) + (d + j) - fb) ltac:(lia)) as G6.
      pose proof (Hrg (mp_addr T ioff istride step p (mp_ent K 0 7) + (d + j) - fb) ltac:(lia)) as G7.
      pose proof (Hrg (mp_addr T ioff istride step p (mp_ent K 0 8) + (d + j) - fb) ltac:(lia)) as G8.
      lia.
  - exact Hj.
  - intros a Ha. simpl in Ha.
    destruct Ha as [Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[Ha|[Ha|Ha]]]]]]]]]; try contradiction; subst a; lia.
Qed.
