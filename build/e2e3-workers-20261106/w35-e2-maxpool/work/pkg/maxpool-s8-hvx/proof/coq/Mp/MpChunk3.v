(* MpChunk3: the later passes (pass t >= 1) of the s8 chunk loop: the vector body now has the previous output as an extra operand. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From VektoRvv Require Import RvvModel.
From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2 MpArr MpChunk MpChunk2.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

(* the max tree of the nine loads (tails Ta..Tg are the arbitrary upper lanes) *)
Definition tree_vec (n : Z) (F : list Z) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Z)
  (T2 T3 T4 T5 T6 T7 T8 T9 T10 Ta Tb Tc Td Te Tf Tg : list Z) : list Z :=
  rv_vmax_vv_s8_list n
    (rv_vmax_vv_s8_list n
       (rv_vmax_vv_s8_list n (vle_t n F a2 T4) (vle_t n F a3 T5) ++ Ta)
       (rv_vmax_vv_s8_list n (vle_t n F a4 T6) (vle_t n F a5 T7) ++ Tb) ++ Tf)
    (rv_vmax_vv_s8_list n
       (rv_vmax_vv_s8_list n
          (rv_vmax_vv_s8_list n (vle_t n F a0 T2) (vle_t n F a1 T3) ++ Tc)
          (vle_t n F a8 T10) ++ Td)
       (rv_vmax_vv_s8_list n (vle_t n F a6 T8) (vle_t n F a7 T9) ++ Te) ++ Tg).

Lemma tree_lane : forall n F a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 Ta Tb Tc Td Te Tf Tg j,
  0 <= j < n ->
  (forall a, In a [a0; a1; a2; a3; a4; a5; a6; a7; a8] -> 0 <= a /\ a + j < Zlength F) ->
  s8 (Znth j (tree_vec n F a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 Ta Tb Tc Td Te Tf Tg) 0) =
  Z.max (Z.max (Z.max (s8 (Znth (a2 + j) F 0)) (s8 (Znth (a3 + j) F 0))) (Z.max (s8 (Znth (a4 + j) F 0)) (s8 (Znth (a5 + j) F 0))))
        (Z.max (Z.max (Z.max (s8 (Znth (a0 + j) F 0)) (s8 (Znth (a1 + j) F 0))) (s8 (Znth (a8 + j) F 0)))
               (Z.max (s8 (Znth (a6 + j) F 0)) (s8 (Znth (a7 + j) F 0)))).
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
  assert (LV : forall a T, 0 <= a -> a + j < Zlength F -> Znth j (vle_t n F a T) 0 = u8 (Znth (a + j) F 0)).
  { intros a T Ha1 Ha2. unfold vle_t. rewrite lane_app with (n := n) by (try apply Zlength_vle_s8; lia).
    apply lane_vle_sub; lia. }
  assert (LS : forall a T, 0 <= a -> a + j < Zlength F -> s8 (Znth j (vle_t n F a T) 0) = s8 (Znth (a + j) F 0)).
  { intros a T Ha1 Ha2. rewrite LV by assumption. apply s8_u8. }
  assert (LM : forall A B T, s8 (Znth j (rv_vmax_vv_s8_list n A B ++ T) 0) = Z.max (s8 (Znth j A 0)) (s8 (Znth j B 0))).
  { intros A B T. rewrite lane_app with (n := n) by (try apply len_vmax_vv; lia).
    rewrite lane_vmax_vv by lia. apply s8_max_vv. }
  unfold tree_vec. rewrite lane_vmax_vv by lia. rewrite s8_max_vv.
  repeat rewrite LM.
  rewrite (LS a0) by tauto. rewrite (LS a1) by tauto. rewrite (LS a2) by tauto. rewrite (LS a3) by tauto.
  rewrite (LS a4) by tauto. rewrite (LS a5) by tauto. rewrite (LS a6) by tauto. rewrite (LS a7) by tauto. rewrite (LS a8) by tauto.
  reflexivity.
Qed.

(* the vector body of the later passes *)
Definition chunk_vec1 (n : Z) (F : list Z) (V : list Z) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Z) (hi : Z)
  (T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21 : list Z) : list Z :=
  rv_vse_s8_list n
    (rv_vmin_s8_list n
       (rv_vmax_vv_s8_list n (rv_vle_s8_list n V ++ T11)
          (tree_vec n F a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 T14 T15 T12 T13 T16 T17 T18 ++ T19) ++ T20)
       hi ++ T21).

Lemma chunk_lane1 : forall n F V a0 a1 a2 a3 a4 a5 a6 a7 a8 hi T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21 j,
  0 <= j < n ->
  (forall a, In a [a0; a1; a2; a3; a4; a5; a6; a7; a8] -> 0 <= a /\ a + j < Zlength F) ->
  Znth j (chunk_vec1 n F V a0 a1 a2 a3 a4 a5 a6 a7 a8 hi T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21) 0 =
  Z.min (Z.max (s8 (Znth j V 0))
    (Z.max (Z.max (Z.max (s8 (Znth (a2 + j) F 0)) (s8 (Znth (a3 + j) F 0))) (Z.max (s8 (Znth (a4 + j) F 0)) (s8 (Znth (a5 + j) F 0))))
           (Z.max (Z.max (Z.max (s8 (Znth (a0 + j) F 0)) (s8 (Znth (a1 + j) F 0))) (s8 (Znth (a8 + j) F 0)))
                  (Z.max (s8 (Znth (a6 + j) F 0)) (s8 (Znth (a7 + j) F 0)))))) (s8 hi).
Proof.
  intros n F V a0 a1 a2 a3 a4 a5 a6 a7 a8 hi T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 T21 j Hj Ha.
  assert (Hn : 0 <= n) by lia.
  pose proof (tree_lane n F a0 a1 a2 a3 a4 a5 a6 a7 a8 T2 T3 T4 T5 T6 T7 T8 T9 T10 T14 T15 T12 T13 T16 T17 T18 j Hj Ha) as HT.
  unfold chunk_vec1. rewrite lane_vse by lia.
  rewrite lane_app with (n := n) by (try apply Zlength_rv_vmin_s8_list; lia).
  rewrite lane_vmin_x by lia. rewrite s8_u8.
  rewrite lane_app with (n := n) by (try apply len_vmax_vv; lia).
  rewrite lane_vmax_vv by lia. rewrite s8_max_vv.
  rewrite lane_app with (n := n) by (try apply Zlength_vle_s8; lia).
  rewrite lane_vle by lia. rewrite s8_u8.
  rewrite lane_app with (n := n) by (try apply len_vmax_vv; lia).
  unfold tree_vec in HT |- *.
  rewrite HT.
  pose proof (s8_range (Znth j V 0)).
  assert (HR : forall a, In a [a0; a1; a2; a3; a4; a5; a6; a7; a8] -> -128 <= s8 (Znth (a + j) F 0) <= 127) by (intros; apply s8_range).
  rewrite s8_in; [reflexivity|].
  pose proof (s8_range hi).
  pose proof (HR a0 ltac:(simpl; tauto)). pose proof (HR a1 ltac:(simpl; tauto)). pose proof (HR a2 ltac:(simpl; tauto)).
  pose proof (HR a3 ltac:(simpl; tauto)). pose proof (HR a4 ltac:(simpl; tauto)). pose proof (HR a5 ltac:(simpl; tauto)).
  pose proof (HR a6 ltac:(simpl; tauto)). pose proof (HR a7 ltac:(simpl; tauto)). pose proof (HR a8 ltac:(simpl; tauto)).
  lia.
Qed.
