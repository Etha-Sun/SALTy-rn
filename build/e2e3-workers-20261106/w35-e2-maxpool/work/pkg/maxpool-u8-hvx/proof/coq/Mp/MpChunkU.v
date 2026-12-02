(* MpChunkU: the u8 twin of MpChunk..MpChunk4: lanes of the vector body of the chunk loop, first pass and later passes.
   For u8 the vle/vmax.vv/vse lanes are the raw bytes; vmax.vx/vmin.vx normalise the scalar (u8). The byte list F is in 0..255
   (hypothesis HF, from mp_ctxu). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From VektoRvv Require Import RvvModel.
From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2 MpArr MpChunk MpChunk2 MpChunk3 MpChunk4.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma u8_in : forall z, 0 <= z < 256 -> u8 z = z.
Proof. intros z H. unfold u8. apply Z.mod_small. lia. Qed.

Lemma u8_u8 : forall z, u8 (u8 z) = u8 z.
Proof. intros z. apply u8_in. apply u8_range. Qed.

Lemma max_u8_max : forall x y, rv_max_u8 x y = Z.max x y.
Proof. intros x y. unfold rv_max_u8. destruct (Z.ltb_spec x y); lia. Qed.

Lemma len_vmax_vv_u : forall n A B, 0 <= n -> Zlength (rv_vmax_vv_u8_list n A B) = n.
Proof. intros. unfold rv_vmax_vv_u8_list. apply Zlength_vmap2. lia. Qed.

Lemma lane_vmax_vv_u : forall n A B j, 0 <= j < n -> Znth j (rv_vmax_vv_u8_list n A B) 0 = Z.max (Znth j A 0) (Znth j B 0).
Proof. intros. unfold rv_vmax_vv_u8_list, vmap2. rewrite Znth_vgen by lia. apply max_u8_max. Qed.

Lemma lane_vle_u : forall n L j, 0 <= j < n -> Znth j (rv_vle_u8_list n L) 0 = Znth j L 0.
Proof. intros. unfold rv_vle_u8_list. rewrite Znth_vgen by lia. reflexivity. Qed.

Lemma lane_vmax_x_u : forall n A x j, 0 <= j < n -> Znth j (rv_vmax_u8_list n A x) 0 = Z.max (u8 (Znth j A 0)) (u8 x).
Proof. intros. unfold rv_vmax_u8_list, vmap1. rewrite Znth_vgen by lia. reflexivity. Qed.

Lemma lane_vmin_x_u : forall n A x j, 0 <= j < n -> Znth j (rv_vmin_u8_list n A x) 0 = Z.min (u8 (Znth j A 0)) (u8 x).
Proof. intros. unfold rv_vmin_u8_list, vmap1. rewrite Znth_vgen by lia. reflexivity. Qed.

Lemma lane_vse_u : forall n V j, 0 <= j < n -> Znth j (rv_vse_u8_list n V) 0 = Znth j V 0.
Proof. intros. unfold rv_vse_u8_list. rewrite Znth_vgen by lia. reflexivity. Qed.

Lemma lane_vle_sub_u : forall n F a j, 0 <= j < n -> 0 <= a -> a + j < Zlength F ->
  Znth j (rv_vle_u8_list n (sublist a (Zlength F) F)) 0 = Znth (a + j) F 0.
Proof.
  intros. rewrite lane_vle_u by lia. rewrite Znth_sublist by lia. f_equal. lia.
Qed.

Definition vle_tu (n : Z) (F : list Z) (a : Z) (T : list Z) : list Z := rv_vle_u8_list n (sublist a (Zlength F) F) ++ T.

Definition tree_vecu (n : Z) (F : list Z) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Z)
  (T2 T3 T4 T5 T6 T7 T8 T9 T10 Ta Tb Tc Td Te Tf Tg : list Z) : list Z :=
  rv_vmax_vv_u8_list n
    (rv_vmax_vv_u8_list n
       (rv_vmax_vv_u8_list n (vle_tu n F a2 T4) (vle_tu n F a3 T5) ++ Ta)
       (rv_vmax_vv_u8_list n (vle_tu n F a4 T6) (vle_tu n F a5 T7) ++ Tb) ++ Tf)
    (rv_vmax_vv_u8_list n
       (rv_vmax_vv_u8_list n
          (rv_vmax_vv_u8_list n (vle_tu n F a0 T2) (vle_tu n F a1 T3) ++ Tc)
          (vle_tu n F a8 T10) ++ Td)
       (rv_vmax_vv_u8_list n (vle_tu n F a6 T8) (vle_tu n F a7 T9) ++ Te) ++ Tg).

Lemma tree_lane_u : forall n F a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 Ta Tb Tc Td Te Tf Tg j,
  0 <= j < n ->
  (forall a, In a [a0; a1; a2; a3; a4; a5; a6; a7; a8] -> 0 <= a /\ a + j < Zlength F) ->
  Znth j (tree_vecu n F a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 Ta Tb Tc Td Te Tf Tg) 0 =
  Z.max (Z.max (Z.max (Znth (a2 + j) F 0) (Znth (a3 + j) F 0)) (Z.max (Znth (a4 + j) F 0) (Znth (a5 + j) F 0)))
        (Z.max (Z.max (Z.max (Znth (a0 + j) F 0) (Znth (a1 + j) F 0)) (Znth (a8 + j) F 0))
               (Z.max (Znth (a6 + j) F 0) (Znth (a7 + j) F 0))).
Proof.
  intros n F a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 Ta Tb Tc Td Te Tf Tg j Hj Ha.
  assert (H0 : 0 <= a0 /\ a0 + j < Zlength F) by (apply Ha; simpl; tauto).
  assert (H1 : 0 <= a1 /\ a1 + j < Zlength F) by (apply Ha; simpl; tauto).
  assert (H2 : 0 <= a2 /\ a2 + j < Zlength F) by (apply Ha; simpl; tauto).
  assert (H3 : 0 <= a3 /\ a3 + j < Zlength F) by (apply Ha; simpl; tauto).
  assert (H4 : 0 <= a4 /\ a4 + j < Zlength F) by (apply Ha; simpl; tauto).
  assert (H5 : 0 <= a5 /\ a5 + j < Zlength F) by (apply Ha; simpl; tauto).
  assert (H6 : 0 <= a6 /\ a6 + j < Zlength F) by (apply Ha; simpl; tauto).
  assert (H7 : 0 <= a7 /\ a7 + j < Zlength F) by (apply Ha; simpl; tauto).
  assert (H8 : 0 <= a8 /\ a8 + j < Zlength F) by (apply Ha; simpl; tauto).
  assert (Hn : 0 <= n) by lia.
  assert (LV : forall a T, 0 <= a -> a + j < Zlength F -> Znth j (vle_tu n F a T) 0 = Znth (a + j) F 0).
  { intros a T Ha1 Ha2. unfold vle_tu. rewrite lane_app with (n := n) by (try apply Zlength_vle_u8; lia).
    apply lane_vle_sub_u; lia. }
  assert (LM : forall A B T, Znth j (rv_vmax_vv_u8_list n A B ++ T) 0 = Z.max (Znth j A 0) (Znth j B 0)).
  { intros A B T. rewrite lane_app with (n := n) by (try apply len_vmax_vv_u; lia).
    apply lane_vmax_vv_u. lia. }
  unfold tree_vecu. rewrite lane_vmax_vv_u by lia.
  repeat rewrite LM.
  rewrite (LV a0) by tauto. rewrite (LV a1) by tauto. rewrite (LV a2) by tauto. rewrite (LV a3) by tauto.
  rewrite (LV a4) by tauto. rewrite (LV a5) by tauto. rewrite (LV a6) by tauto. rewrite (LV a7) by tauto. rewrite (LV a8) by tauto.
  reflexivity.
Qed.

(* first pass vector body *)
Definition chunk_vecu (n : Z) (F : list Z) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Z) (lo hi : Z)
  (T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 : list Z) : list Z :=
  rv_vse_u8_list n
    (rv_vmin_u8_list n
       (rv_vmax_u8_list n
          (tree_vecu n F a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 T13 T14 T11 T12 T15 T16 T17 ++ T18)
          lo ++ T19)
       hi ++ T20).

Lemma chunk_laneu : forall n F a0 a1 a2 a3 a4 a5 a6 a7 a8 lo hi T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 j,
  0 <= j < n ->
  (forall a, In a [a0; a1; a2; a3; a4; a5; a6; a7; a8] -> 0 <= a /\ a + j < Zlength F) ->
  Znth j (chunk_vecu n F a0 a1 a2 a3 a4 a5 a6 a7 a8 lo hi T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20) 0 =
  Z.min (Z.max (u8 (Z.max (Z.max (Z.max (Znth (a2 + j) F 0) (Znth (a3 + j) F 0)) (Z.max (Znth (a4 + j) F 0) (Znth (a5 + j) F 0)))
           (Z.max (Z.max (Z.max (Znth (a0 + j) F 0) (Znth (a1 + j) F 0)) (Znth (a8 + j) F 0))
                  (Z.max (Znth (a6 + j) F 0) (Znth (a7 + j) F 0))))) (u8 lo)) (u8 hi).
Proof.
  intros n F a0 a1 a2 a3 a4 a5 a6 a7 a8 lo hi T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 j Hj Ha.
  pose proof (tree_lane_u n F a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 T13 T14 T11 T12 T15 T16 T17 j Hj Ha) as HT.
  assert (Hn : 0 <= n) by lia.
  unfold chunk_vecu. rewrite lane_vse_u by lia.
  rewrite lane_app with (n := n) by (try apply Zlength_rv_vmin_u8_list; lia).
  rewrite lane_vmin_x_u by lia.
  rewrite lane_app with (n := n) by (try apply Zlength_rv_vmax_u8_list; lia).
  rewrite lane_vmax_x_u by lia.
  rewrite lane_app with (n := n) by (try apply len_vmax_vv_u; lia).
  unfold tree_vecu in HT |- *.
  rewrite HT.
  pose proof (u8_range lo) as R1.
  match goal with |- context [u8 (Z.max (u8 ?t) (u8 lo))] =>
    pose proof (u8_range t) as R2;
    rewrite (u8_in (Z.max (u8 t) (u8 lo))) by lia
  end.
  reflexivity.
Qed.

(* later passes vector body *)
Definition chunk_vec1u (n : Z) (F : list Z) (V : list Z) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Z) (hi : Z)
  (T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21 : list Z) : list Z :=
  rv_vse_u8_list n
    (rv_vmin_u8_list n
       (rv_vmax_vv_u8_list n (rv_vle_u8_list n V ++ T11)
          (tree_vecu n F a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 T14 T15 T12 T13 T16 T17 T18 ++ T19) ++ T20)
       hi ++ T21).

Lemma chunk_lane1u : forall n F V a0 a1 a2 a3 a4 a5 a6 a7 a8 hi T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21 j,
  0 <= j < n ->
  (forall a, In a [a0; a1; a2; a3; a4; a5; a6; a7; a8] -> 0 <= a /\ a + j < Zlength F) ->
  Znth j (chunk_vec1u n F V a0 a1 a2 a3 a4 a5 a6 a7 a8 hi T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21) 0 =
  Z.min (u8 (Z.max (Znth j V 0)
    (Z.max (Z.max (Z.max (Znth (a2 + j) F 0) (Znth (a3 + j) F 0)) (Z.max (Znth (a4 + j) F 0) (Znth (a5 + j) F 0)))
           (Z.max (Z.max (Z.max (Znth (a0 + j) F 0) (Znth (a1 + j) F 0)) (Znth (a8 + j) F 0))
                  (Z.max (Znth (a6 + j) F 0) (Znth (a7 + j) F 0)))))) (u8 hi).
Proof.
  intros n F V a0 a1 a2 a3 a4 a5 a6 a7 a8 hi T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21 j Hj Ha.
  assert (Hn : 0 <= n) by lia.
  pose proof (tree_lane_u n F a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 T14 T15 T12 T13 T16 T17 T18 j Hj Ha) as HT.
  unfold chunk_vec1u. rewrite lane_vse_u by lia.
  rewrite lane_app with (n := n) by (try apply Zlength_rv_vmin_u8_list; lia).
  rewrite lane_vmin_x_u by lia.
  rewrite lane_app with (n := n) by (try apply len_vmax_vv_u; lia).
  rewrite lane_vmax_vv_u by lia.
  rewrite lane_app with (n := n) by (try apply Zlength_vle_u8; lia).
  rewrite lane_vle_u by lia.
  rewrite lane_app with (n := n) by (try apply len_vmax_vv_u; lia).
  unfold tree_vecu in HT |- *.
  rewrite HT.
  reflexivity.
Qed.
