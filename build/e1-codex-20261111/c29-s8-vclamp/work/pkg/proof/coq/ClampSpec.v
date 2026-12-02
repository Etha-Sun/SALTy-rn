From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Local Open Scope Z_scope.
Definition c29_clamp (lo hi x : Z) : Z := Z.min (Z.max x lo) hi.
Definition c29_out (lo hi n : Z) (L : list Z) : list Z :=
  vgen n (fun j => c29_clamp lo hi (s8 (Znth j L 0))).
Lemma c29_order : forall lo hi x, lo <= hi ->
  Z.max (Z.min x hi) lo = c29_clamp lo hi x.
Proof.
 intros. unfold c29_clamp.
 destruct (Z_le_dec x lo); destruct (Z_le_dec x hi);
 rewrite ?Z.min_l, ?Z.min_r, ?Z.max_l, ?Z.max_r by lia; lia.
Qed.
Lemma c29_out_zero : forall lo hi L, c29_out lo hi 0 L = [].
Proof. reflexivity. Qed.
Lemma c29_out_length : forall lo hi n L, 0 <= n -> Zlength (c29_out lo hi n L) = n.
Proof. intros. unfold c29_out. apply Zlength_vgen. lia. Qed.
Lemma c29_s8_small : forall a, -128 <= a <= 127 -> s8 a = a.
Proof.
 intros a H. unfold s8.
 destruct (Z_lt_dec a 0).
 - assert (E : a mod 256 = a + 256).
   { rewrite <- (Z.mod_add a 1 256) by lia. apply Z.mod_small. lia. }
   rewrite E. destruct (a + 256 <? 128) eqn:C; [apply Z.ltb_lt in C; lia | lia].
 - rewrite Z.mod_small by lia. destruct (a <? 128) eqn:C; [reflexivity | apply Z.ltb_ge in C; lia].
Qed.
Lemma c29_s8_u8 : forall a, s8 (u8 a) = s8 a.
Proof. intros. unfold s8,u8. rewrite Z.mod_mod by lia. reflexivity. Qed.
Lemma c29_tail_lane : forall n (f : Z -> Z) T j,
  0 <= j < n -> Znth j (vgen n f ++ T) 0 = f j.
Proof.
 intros. rewrite app_Znth1.
 - rewrite Znth_vgen by lia. reflexivity.
 - rewrite Zlength_vgen by lia. lia.
Qed.
Definition c29_rvv_chunk lo hi vl X Tx Ta Tb :=
 rv_vse_s8_list vl
  (rv_vmin_s8_list vl (rv_vmax_s8_list vl (rv_vle_s8_list vl X ++ Tx) lo ++ Ta) hi ++ Tb).
Lemma c29_chunk : forall lo hi vl X Tx Ta Tb,
 -128 <= lo <= hi -> hi <= 127 -> 0 <= vl ->
 c29_rvv_chunk lo hi vl X Tx Ta Tb = c29_out lo hi vl X.
Proof.
 intros lo hi vl X Tx Ta Tb Hlo Hhi Hvl.
 unfold c29_rvv_chunk,c29_out,rv_vse_s8_list.
 apply (proj2 (list_eq_ext _ _ 0)). split.
 - rewrite !Zlength_vgen by lia. reflexivity.
 - intros j Hj. rewrite Zlength_vgen in Hj by lia.
   rewrite !Znth_vgen by lia.
   unfold rv_vmin_s8_list,rv_vmax_s8_list,rv_vle_s8_list,vmap1.
   repeat rewrite c29_tail_lane by lia.
   rewrite !c29_s8_u8.
   rewrite (c29_s8_small lo), (c29_s8_small hi) by lia.
   rewrite (c29_s8_small (Z.max (s8 (Znth j X 0)) lo)).
   + rewrite c29_s8_small; [reflexivity |].
     pose proof (s8_range (Znth j X 0)).
     split; [apply Z.min_glb; [apply Z.le_trans with lo; [lia|apply Z.le_max_r]|lia]|apply Z.le_trans with hi; [apply Z.le_min_r|lia]].
   + pose proof (s8_range (Znth j X 0)). split.
     * apply Z.le_trans with lo; [lia|apply Z.le_max_r].
     * apply Z.max_lub; lia.
Qed.
Lemma c29_out_append : forall lo hi k n m X,
 0 <= k -> 0 <= n -> k+n <= m -> m <= Zlength X ->
 c29_out lo hi k X ++ c29_out lo hi n (sublist k m X) = c29_out lo hi (k+n) X.
Proof.
 intros lo hi k n m X Hk Hn Hm HX.
 apply (proj2 (list_eq_ext _ _ 0)). split.
 - rewrite Zlength_app,!c29_out_length by lia. reflexivity.
 - intros j Hj. rewrite Zlength_app,!c29_out_length in Hj by lia.
   destruct (Z_lt_dec j k).
   + rewrite app_Znth1 by (rewrite c29_out_length by lia;lia).
     unfold c29_out. rewrite !Znth_vgen by lia. reflexivity.
   + rewrite app_Znth2 by (rewrite c29_out_length by lia;lia).
     rewrite c29_out_length by lia. unfold c29_out.
     rewrite !Znth_vgen by lia. rewrite Znth_sublist by lia.
     replace (j-k+k) with j by lia. reflexivity.
Qed.
