(* MpChunk: lane lemmas for the vector body of the s8 chunk loop (VLEN-independent): the list expression the QCP contracts
   produce for  vle x9 ; vmax tree ; vmax.vx lo ; vmin.vx hi ; vse   is, lane by lane, the model's clamped max tree. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2.
Import ListNotations.
Local Open Scope Z_scope.

Lemma s8_u8 : forall z, s8 (u8 z) = s8 z.
Proof.
  intros z. unfold s8, u8. rewrite Zmod_mod. reflexivity.
Qed.

Lemma s8_in : forall z, -128 <= z <= 127 -> s8 z = z.
Proof.
  intros z H. unfold s8.
  destruct (Z_le_dec 0 z).
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec z 128); lia.
  - assert (Hm : z mod 256 = z + 256) by (rewrite <- (Z.mod_add z 1 256) by lia; apply Z.mod_small; lia).
    rewrite Hm. destruct (Z.ltb_spec (z + 256) 128); lia.
Qed.

Lemma s8_s8 : forall z, s8 (s8 z) = s8 z.
Proof. intros z. apply s8_in. apply s8_range. Qed.

Lemma s8_max_vv : forall x y, s8 (rv_max_s8 x y) = Z.max (s8 x) (s8 y).
Proof.
  intros x y. unfold rv_max_s8. destruct (Z.ltb_spec (s8 x) (s8 y)); lia.
Qed.

(* lanes *)
Lemma lane_app : forall (A T : list Z) j n, Zlength A = n -> 0 <= j < n -> Znth j (A ++ T) 0 = Znth j A 0.
Proof. intros. apply app_Znth1. lia. Qed.

Lemma len_vmax_vv : forall n A B, 0 <= n -> Zlength (rv_vmax_vv_s8_list n A B) = n.
Proof. intros. unfold rv_vmax_vv_s8_list. apply Zlength_vmap2. lia. Qed.

Lemma lane_vmax_vv : forall n A B j, 0 <= j < n -> Znth j (rv_vmax_vv_s8_list n A B) 0 = rv_max_s8 (Znth j A 0) (Znth j B 0).
Proof. intros. unfold rv_vmax_vv_s8_list, vmap2. rewrite Znth_vgen by lia. reflexivity. Qed.

Lemma lane_vle : forall n L j, 0 <= j < n -> Znth j (rv_vle_s8_list n L) 0 = u8 (Znth j L 0).
Proof. intros. unfold rv_vle_s8_list. rewrite Znth_vgen by lia. reflexivity. Qed.

Lemma lane_vmax_x : forall n A x j, 0 <= j < n -> Znth j (rv_vmax_s8_list n A x) 0 = u8 (Z.max (s8 (Znth j A 0)) (s8 x)).
Proof. intros. unfold rv_vmax_s8_list, vmap1. rewrite Znth_vgen by lia. reflexivity. Qed.

Lemma lane_vmin_x : forall n A x j, 0 <= j < n -> Znth j (rv_vmin_s8_list n A x) 0 = u8 (Z.min (s8 (Znth j A 0)) (s8 x)).
Proof. intros. unfold rv_vmin_s8_list, vmap1. rewrite Znth_vgen by lia. reflexivity. Qed.

Lemma lane_vse : forall n V j, 0 <= j < n -> Znth j (rv_vse_s8_list n V) 0 = s8 (Znth j V 0).
Proof. intros. unfold rv_vse_s8_list. rewrite Znth_vgen by lia. reflexivity. Qed.

Lemma lane_vle_sub : forall n F a j, 0 <= j < n -> 0 <= a -> a + j < Zlength F ->
  Znth j (rv_vle_s8_list n (sublist a (Zlength F) F)) 0 = u8 (Znth (a + j) F 0).
Proof.
  intros. rewrite lane_vle by lia. f_equal. rewrite Znth_sublist by lia. f_equal. lia.
Qed.

(* the vle lanes of the nine loads (with the arbitrary tails T2..T10) *)
Definition vle_t (n : Z) (F : list Z) (a : Z) (T : list Z) : list Z := rv_vle_s8_list n (sublist a (Zlength F) F) ++ T.

(* the whole vector body as it appears in the contracts' goals *)
Definition chunk_vec (n : Z) (F : list Z) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Z) (lo hi : Z)
  (T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 : list Z) : list Z :=
  rv_vse_s8_list n
    (rv_vmin_s8_list n
       (rv_vmax_s8_list n
          (rv_vmax_vv_s8_list n
             (rv_vmax_vv_s8_list n
                (rv_vmax_vv_s8_list n (vle_t n F a2 T4) (vle_t n F a3 T5) ++ T13)
                (rv_vmax_vv_s8_list n (vle_t n F a4 T6) (vle_t n F a5 T7) ++ T14) ++ T16)
             (rv_vmax_vv_s8_list n
                (rv_vmax_vv_s8_list n
                   (rv_vmax_vv_s8_list n (vle_t n F a0 T2) (vle_t n F a1 T3) ++ T11)
                   (vle_t n F a8 T10) ++ T12)
                (rv_vmax_vv_s8_list n (vle_t n F a6 T8) (vle_t n F a7 T9) ++ T15) ++ T17) ++ T18)
          lo ++ T19)
       hi ++ T20).

Lemma chunk_lane : forall n F a0 a1 a2 a3 a4 a5 a6 a7 a8 lo hi T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 j,
  0 <= j < n ->
  (forall a, In a [a0; a1; a2; a3; a4; a5; a6; a7; a8] -> 0 <= a /\ a + j < Zlength F) ->
  Znth j (chunk_vec n F a0 a1 a2 a3 a4 a5 a6 a7 a8 lo hi T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20) 0 =
  Z.min (Z.max
    (Z.max (Z.max (Z.max (s8 (Znth (a2 + j) F 0)) (s8 (Znth (a3 + j) F 0))) (Z.max (s8 (Znth (a4 + j) F 0)) (s8 (Znth (a5 + j) F 0))))
           (Z.max (Z.max (Z.max (s8 (Znth (a0 + j) F 0)) (s8 (Znth (a1 + j) F 0))) (s8 (Znth (a8 + j) F 0)))
                  (Z.max (s8 (Znth (a6 + j) F 0)) (s8 (Znth (a7 + j) F 0)))))
    (s8 lo)) (s8 hi).
Proof.
  intros n F a0 a1 a2 a3 a4 a5 a6 a7 a8 lo hi T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18 T19 T20 j Hj Ha.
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
  unfold chunk_vec. rewrite lane_vse by lia. rewrite lane_app with (n := n) by (try apply Zlength_rv_vmin_s8_list; lia).
  rewrite lane_vmin_x by lia. rewrite s8_u8.
  rewrite lane_app with (n := n) by (try apply Zlength_rv_vmax_s8_list; lia).
  rewrite lane_vmax_x by lia. rewrite s8_u8.
  repeat rewrite LM.
  rewrite (LS a0) by tauto. rewrite (LS a1) by tauto. rewrite (LS a2) by tauto. rewrite (LS a3) by tauto.
  rewrite (LS a4) by tauto. rewrite (LS a5) by tauto. rewrite (LS a6) by tauto. rewrite (LS a7) by tauto. rewrite (LS a8) by tauto.
  pose proof (s8_range (Znth (a0 + j) F 0)). pose proof (s8_range (Znth (a1 + j) F 0)). pose proof (s8_range (Znth (a2 + j) F 0)).
  pose proof (s8_range (Znth (a3 + j) F 0)). pose proof (s8_range (Znth (a4 + j) F 0)). pose proof (s8_range (Znth (a5 + j) F 0)).
  pose proof (s8_range (Znth (a6 + j) F 0)). pose proof (s8_range (Znth (a7 + j) F 0)). pose proof (s8_range (Znth (a8 + j) F 0)).
  pose proof (s8_range lo). pose proof (s8_range hi).
  rewrite (s8_in (Z.max _ (s8 lo))) by lia.
  rewrite s8_in by lia.
  reflexivity.
Qed.
