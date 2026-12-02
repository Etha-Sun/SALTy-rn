(* Lane-wise unfolding of the symbolic register lists that QCP produces for the RVV kernel (every intrinsic result is
   (op_list vl args) ++ tail) and the extensionality / chaining lemmas tying the written chunk to cvt_rvv_list.
   Used by the entail / return witnesses of the kernel proof. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From CvtLanes Require Import LaneBase RvvLanes RvvLists RvvSpec.
Import ListNotations.
Local Open Scope Z_scope.

Lemma Zlength_vmap1 : forall f vl X, 0 <= vl -> Zlength (vmap1 f vl X) = vl.
Proof. intros. unfold vmap1. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vse8_list : forall vl V, 0 <= vl -> Zlength (vse8_list vl V) = vl.
Proof. intros. unfold vse8_list. apply Zlength_vgen; lia. Qed.

Lemma Znth_app_vgen : forall {A : Type} vl (g : Z -> A) (T : list A) j d,
  0 <= j < vl -> Znth j (vgen vl g ++ T) d = g j.
Proof. intros. rewrite app_Znth1 by (rewrite Zlength_vgen; lia). apply Znth_vgen; lia. Qed.

Lemma Znth_vle32 : forall vl L T j,
  0 <= j < vl -> Znth j (vle32_list vl L ++ T) 0 = bits32 (Znth j L (of32 0)).
Proof. intros. unfold vle32_list. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vfmul_vf : forall vl X s T j, 0 <= j < vl ->
  Znth j (vfmul_vf_list vl X s ++ T) 0 = bits32 (rvv_vfmul_vf (of32 (Znth j X 0)) s).
Proof. intros. unfold vfmul_vf_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vfmax_vf : forall vl X s T j, 0 <= j < vl ->
  Znth j (vfmax_vf_list vl X s ++ T) 0 = bits32 (rvv_vfmax_vf (of32 (Znth j X 0)) s).
Proof. intros. unfold vfmax_vf_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vfmin_vf : forall vl X s T j, 0 <= j < vl ->
  Znth j (vfmin_vf_list vl X s ++ T) 0 = bits32 (rvv_vfmin_vf (of32 (Znth j X 0)) s).
Proof. intros. unfold vfmin_vf_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vfcvt_x_f : forall vl X T j, 0 <= j < vl ->
  Znth j (vfcvt_x_f_list vl X ++ T) 0 = rvv_vfcvt_x_f (of32 (Znth j X 0)).
Proof. intros. unfold vfcvt_x_f_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vadd_vx : forall vl X s T j, 0 <= j < vl ->
  Znth j (vadd_vx_list vl X s ++ T) 0 = rvv_vadd_vx (Znth j X 0) s.
Proof. intros. unfold vadd_vx_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vncvt16 : forall vl X T j, 0 <= j < vl ->
  Znth j (vncvt16_list vl X ++ T) 0 = rvv_vncvt16 (Znth j X 0).
Proof. intros. unfold vncvt16_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.
Lemma Znth_vncvt8 : forall vl X T j, 0 <= j < vl ->
  Znth j (vncvt8_list vl X ++ T) 0 = rvv_vncvt8 (Znth j X 0).
Proof. intros. unfold vncvt8_list, vmap1. rewrite Znth_app_vgen by lia. reflexivity. Qed.

Create HintDb znth.
#[global] Hint Rewrite Znth_vle32 Znth_vfmul_vf Znth_vfmax_vf Znth_vfmin_vf Znth_vfcvt_x_f Znth_vadd_vx
  Znth_vncvt16 Znth_vncvt8 using lia : znth.
#[global] Hint Rewrite of32_bits32 : znth.

Lemma Znth_map_poly : forall {A B : Type} (f : A -> B) (L : list A) j (d : B) (d' : A),
  0 <= j < Zlength L -> Znth j (map f L) d = f (Znth j L d').
Proof.
  intros A B f L j d d' H. unfold Znth.
  assert (Hn : (Z.to_nat j < length L)%nat) by (rewrite Zlength_correct in H; lia).
  rewrite (nth_indep (map f L) d (f d')) by (rewrite length_map; assumption).
  rewrite map_nth. reflexivity.
Qed.

(* a written chunk equals cvt_rvv_list of the source slice if it does so lane by lane *)
Lemma chunk_ext : forall zp sc r (V : list Z) S, 0 <= r -> Zlength S = r ->
  (forall j, 0 <= j < r -> rvv_vse8 (Znth j V 0) = cvt_rvv_lane zp sc (Znth j S (of32 0))) ->
  vse8_list r V = cvt_rvv_list zp sc S.
Proof.
  intros zp sc r V S Hr HS H. apply (proj2 (list_eq_ext _ _ 0)). split.
  - unfold cvt_rvv_list. rewrite Zlength_vse8_list by lia. rewrite !Zlength_correct, length_map. rewrite Zlength_correct in HS. lia.
  - intros j Hj. rewrite Zlength_vse8_list in Hj by lia.
    unfold vse8_list. rewrite Znth_vgen by lia.
    unfold cvt_rvv_list. rewrite (Znth_map_poly (cvt_rvv_lane zp sc) S j 0 (of32 0)) by lia.
    apply H; lia.
Qed.

Lemma chain_pure : forall zp sc (A : list fp32) k r k' (V : list Z),
  0 <= k -> 0 <= r -> k' = k + r -> k' <= Zlength A ->
  (forall j, 0 <= j < r -> rvv_vse8 (Znth j V 0) = cvt_rvv_lane zp sc (Znth (j + k) A (of32 0))) ->
  cvt_rvv_list zp sc (sublist 0 k A) ++ vse8_list r V = cvt_rvv_list zp sc (sublist 0 k' A).
Proof.
  intros zp sc A k r k' V Hk Hr Hk' HA H. subst k'.
  rewrite (sublist_split 0 (k + r) k A) by lia.
  unfold cvt_rvv_list at 2. rewrite map_app. fold (cvt_rvv_list zp sc (sublist 0 k A)).
  f_equal. fold (cvt_rvv_list zp sc (sublist k (k + r) A)).
  apply chunk_ext; [lia | rewrite Zlength_sublist; lia |].
  intros j Hj. rewrite Znth_sublist by (try rewrite Zlength_sublist; lia).
  apply H; lia.
Qed.

#[global] Hint Rewrite (@Znth_sublist fp32 (of32 0)) using lia : znth.

Lemma sublist_sublist : forall {A : Type} (d : A) (l : list A) a b c e,
  0 <= c -> 0 <= a <= b -> b <= e - c -> e <= Zlength l ->
  sublist a b (sublist c e l) = sublist (a + c) (b + c) l.
Proof.
  intros A d l a b c e Hc Hab Hbe He.
  assert (Hl1 : Zlength (sublist c e l) = e - c) by (apply Zlength_sublist; lia).
  assert (Hl2 : Zlength (sublist a b (sublist c e l)) = b - a) by (apply Zlength_sublist; lia).
  assert (Hl3 : Zlength (sublist (a + c) (b + c) l) = b - a) by (rewrite Zlength_sublist; lia).
  apply (proj2 (list_eq_ext _ _ d)). split; [lia|].
  intros i Hi. rewrite Hl2 in Hi.
  rewrite (Znth_sublist d a i b) by lia.
  rewrite (Znth_sublist d c (i + a) e) by lia.
  rewrite (Znth_sublist d (a + c) i (b + c)) by lia.
  f_equal. lia.
Qed.
