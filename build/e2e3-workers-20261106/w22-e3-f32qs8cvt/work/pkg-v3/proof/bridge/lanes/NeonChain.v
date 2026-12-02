(* Lane-wise unfolding of the symbolic register lists that QCP produces for the NEON kernel and the range / extensionality
   lemmas tying the written chunks to cvt_neon_list.  Used by the entail / return / partial-solve witnesses of the NEON kernel proof. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From CvtLanes Require Import LaneBase CvtOps NeonLanes RvvLists NeonLists Chain.
Import ListNotations.
Local Open Scope Z_scope.

(* ---------- value ranges ---------- *)
Lemma lanes_in_Znth : forall lo hi V j, lanes_in lo hi V -> lo <= 0 <= hi -> lo <= Znth j V 0 <= hi.
Proof.
  intros lo hi V j H H0. unfold lanes_in in H. unfold Znth.
  destruct (nth_in_or_default (Z.to_nat j) V 0) as [Hin | Hd].
  - rewrite Forall_forall in H. apply H. exact Hin.
  - rewrite Hd. exact H0.
Qed.

Lemma lanes_in_intro : forall lo hi V, (forall j, 0 <= j < Zlength V -> lo <= Znth j V 0 <= hi) -> lanes_in lo hi V.
Proof.
  intros lo hi V H. unfold lanes_in. apply Forall_forall. intros x Hx.
  destruct (In_nth V x 0 Hx) as [n [Hn E]]. subst x.
  pose proof (H (Z.of_nat n)) as H1. unfold Znth in H1. rewrite Nat2Z.id in H1.
  apply H1. rewrite Zlength_correct. lia.
Qed.

Lemma lanes_in_vgen : forall lo hi n g, 0 <= n -> (forall j, 0 <= j < n -> lo <= g j <= hi) -> lanes_in lo hi (vgen n g).
Proof.
  intros lo hi n g Hn H. apply lanes_in_intro. intros j Hj.
  rewrite Zlength_vgen in Hj by lia. rewrite Znth_vgen by lia. apply H; lia.
Qed.

Lemma lanes_in_vqmovn_s16 : forall X, lanes_in (-128) 127 (neon_vqmovn_s16_list X).
Proof.
  intros X. unfold neon_vqmovn_s16_list. apply lanes_in_vgen; [lia |]. intros j Hj.
  unfold neon_vqmovn_s16, sat. lia.
Qed.

Lemma lanes_in_vcombine_s8 : forall lo hi X Y, lo <= 0 <= hi -> lanes_in lo hi X -> lanes_in lo hi Y ->
  lanes_in lo hi (neon_vcombine_s8_list X Y).
Proof.
  intros lo hi X Y H0 HX HY. unfold neon_vcombine_s8_list. apply lanes_in_vgen; [lia |]. intros j Hj.
  destruct (j <? 8); apply lanes_in_Znth; assumption.
Qed.

Lemma lanes_in_vext_s8 : forall lo hi n X Y, lo <= 0 <= hi -> lanes_in lo hi X -> lanes_in lo hi Y ->
  lanes_in lo hi (neon_vext_s8_list n X Y).
Proof.
  intros lo hi n X Y H0 HX HY. unfold neon_vext_s8_list. apply lanes_in_vgen; [lia |]. intros j Hj.
  destruct (n + j <? 8); apply lanes_in_Znth; assumption.
Qed.

Ltac lanes_range :=
  repeat first [ apply lanes_in_vqmovn_s16
               | apply lanes_in_vcombine_s8; [lia | | ]
               | apply lanes_in_vext_s8; [lia | | ] ].

(* ---------- lengths and lanes of the list functions ---------- *)
Lemma Zlength_nvld1q : forall L, Zlength (neon_vld1q_f32_list L) = 4.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_nvmulq : forall X Y, Zlength (neon_vmulq_f32_list X Y) = 4.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_nvcvtn : forall X, Zlength (neon_vcvtnq_s32_f32_list X) = 4.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_nqmovn32 : forall X, Zlength (neon_vqmovn_s32_list X) = 4.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_nqadd16 : forall X Y, Zlength (neon_vqaddq_s16_list X Y) = 8.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_nqmovn16 : forall X, Zlength (neon_vqmovn_s16_list X) = 8.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_ncomb16 : forall X Y, Zlength (neon_vcombine_s16_list X Y) = 8.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_ncomb8 : forall X Y, Zlength (neon_vcombine_s8_list X Y) = 16.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_nvext : forall n X Y, Zlength (neon_vext_s8_list n X Y) = 8.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_ndup : forall {A : Type} (x : A) n, 0 <= n -> Zlength (neon_dup_list x n) = n.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_nlane_u32 : forall V l, Zlength (neon_vst1_lane_u32_list V l) = 4.
Proof. intros. reflexivity. Qed.
Lemma Zlength_nlane_u16 : forall V l, Zlength (neon_vst1_lane_u16_list V l) = 2.
Proof. intros. reflexivity. Qed.

Lemma Znth_nvld1q : forall L j, 0 <= j < 4 -> Znth j (neon_vld1q_f32_list L) 0 = bits32 (Znth j L nz0).
Proof. intros. unfold neon_vld1q_f32_list. rewrite Znth_vgen by lia. reflexivity. Qed.
Lemma Znth_nvmulq : forall X Y j, 0 <= j < 4 ->
  Znth j (neon_vmulq_f32_list X Y) 0 = bits32 (neon_vmulq_f32 (of32 (Znth j X 0)) (of32 (Znth j Y 0))).
Proof. intros. unfold neon_vmulq_f32_list. rewrite Znth_vgen by lia. reflexivity. Qed.
Lemma Znth_nvcvtn : forall X j, 0 <= j < 4 ->
  Znth j (neon_vcvtnq_s32_f32_list X) 0 = neon_vcvtnq_s32_f32 (of32 (Znth j X 0)).
Proof. intros. unfold neon_vcvtnq_s32_f32_list. rewrite Znth_vgen by lia. reflexivity. Qed.
Lemma Znth_nqmovn32 : forall X j, 0 <= j < 4 -> Znth j (neon_vqmovn_s32_list X) 0 = neon_vqmovn_s32 (Znth j X 0).
Proof. intros. unfold neon_vqmovn_s32_list. rewrite Znth_vgen by lia. reflexivity. Qed.
Lemma Znth_nqadd16 : forall X Y j, 0 <= j < 8 ->
  Znth j (neon_vqaddq_s16_list X Y) 0 = neon_vqaddq_s16 (Znth j X 0) (Znth j Y 0).
Proof. intros. unfold neon_vqaddq_s16_list. rewrite Znth_vgen by lia. reflexivity. Qed.
Lemma Znth_nqmovn16 : forall X j, 0 <= j < 8 -> Znth j (neon_vqmovn_s16_list X) 0 = neon_vqmovn_s16 (Znth j X 0).
Proof. intros. unfold neon_vqmovn_s16_list. rewrite Znth_vgen by lia. reflexivity. Qed.
Lemma Znth_ncomb16 : forall X Y j, 0 <= j < 8 ->
  Znth j (neon_vcombine_s16_list X Y) 0 = if j <? 4 then Znth j X 0 else Znth (j - 4) Y 0.
Proof. intros. unfold neon_vcombine_s16_list. rewrite Znth_vgen by lia. reflexivity. Qed.
Lemma Znth_ncomb8 : forall X Y j, 0 <= j < 16 ->
  Znth j (neon_vcombine_s8_list X Y) 0 = if j <? 8 then Znth j X 0 else Znth (j - 8) Y 0.
Proof. intros. unfold neon_vcombine_s8_list. rewrite Znth_vgen by lia. reflexivity. Qed.
Lemma Znth_nvext : forall n X Y j, 0 <= j < 8 ->
  Znth j (neon_vext_s8_list n X Y) 0 = if n + j <? 8 then Znth (n + j) X 0 else Znth (n + j - 8) Y 0.
Proof. intros. unfold neon_vext_s8_list. rewrite Znth_vgen by lia. reflexivity. Qed.
Lemma Znth_ndup : forall (x n j d : Z), 0 <= j < n -> Znth j (neon_dup_list x n) d = x.
Proof. intros. unfold neon_dup_list. rewrite Znth_vgen by lia. reflexivity. Qed.

Create HintDb nznth.
#[global] Hint Rewrite Znth_nvld1q Znth_nvmulq Znth_nvcvtn Znth_nqmovn32 Znth_nqadd16 Znth_nqmovn16 Znth_ncomb16
  Znth_ncomb8 Znth_nvext Znth_ndup using lia : nznth.
#[global] Hint Rewrite Zlength_nvld1q Zlength_nvmulq Zlength_nvcvtn Zlength_nqmovn32 Zlength_nqadd16 Zlength_nqmovn16
  Zlength_ncomb16 Zlength_ncomb8 Zlength_nvext : nzl.
#[global] Hint Rewrite of32_bits32 : nznth.

(* a chunk equals cvt_neon_list of the source slice if it does so lane by lane *)
Lemma neon_chunk_ext : forall zp sc r (V : list Z) S, 0 <= r -> Zlength V = r -> Zlength S = r ->
  (forall j, 0 <= j < r -> Znth j V 0 = cvt_neon_lane zp sc (Znth j S nz0)) ->
  V = cvt_neon_list zp sc S.
Proof.
  intros zp sc r V S Hr HV HS H. apply (proj2 (list_eq_ext _ _ 0)). split.
  - assert (Zlength (cvt_neon_list zp sc S) = r) as HL.
    { unfold cvt_neon_list. rewrite Zlength_correct, length_map. rewrite <- Zlength_correct. exact HS. }
    lia.
  - intros j Hj. rewrite HV in Hj.
    unfold cvt_neon_list. rewrite (Znth_map_poly (cvt_neon_lane zp sc) S j 0 nz0) by lia.
    apply H; lia.
Qed.

Lemma neon_chain_pure : forall zp sc (A : list fp32) k r k' (V : list Z),
  0 <= k -> 0 <= r -> k' = k + r -> k' <= Zlength A -> Zlength V = r ->
  (forall j, 0 <= j < r -> Znth j V 0 = cvt_neon_lane zp sc (Znth (j + k) A nz0)) ->
  cvt_neon_list zp sc (sublist 0 k A) ++ V = cvt_neon_list zp sc (sublist 0 k' A).
Proof.
  intros zp sc A k r k' V Hk Hr Hk' HA HV H. subst k'.
  rewrite (sublist_split 0 (k + r) k A) by lia.
  unfold cvt_neon_list at 2. rewrite map_app. fold (cvt_neon_list zp sc (sublist 0 k A)).
  f_equal. fold (cvt_neon_list zp sc (sublist k (k + r) A)).
  apply (neon_chunk_ext zp sc r); [lia | exact HV | rewrite Zlength_sublist; lia |].
  intros j Hj. rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
  apply H; lia.
Qed.

Lemma cvt_neon_lane_unfold : forall zp sc x,
  cvt_neon_lane zp sc x = neon_vqmovn_s16 (neon_vqaddq_s16 (neon_vqmovn_s32 (neon_vcvtnq_s32_f32 (neon_vmulq_f32 x sc))) zp).
Proof. reflexivity. Qed.
