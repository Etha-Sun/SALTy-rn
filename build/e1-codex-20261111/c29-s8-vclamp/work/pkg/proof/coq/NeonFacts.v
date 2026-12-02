From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C29 Require Import ClampSpec.
Import ListNotations.
Local Open Scope Z_scope.

Lemma c29_nread_wrap : forall x,
 NeonLib.s8 (w8 x) = RvvModel.s8 x.
Proof. reflexivity. Qed.
Lemma c29_nread_min : forall a b,
 NeonLib.s8 (nl_smin8 a b) = Z.min (NeonLib.s8 a) (NeonLib.s8 b).
Proof.
 intros. unfold nl_smin8. destruct (NeonLib.s8 b <? NeonLib.s8 a) eqn:E.
 - apply Z.ltb_lt in E. rewrite Z.min_r by lia. reflexivity.
 - apply Z.ltb_ge in E. rewrite Z.min_l by lia. reflexivity.
Qed.
Lemma c29_nread_max : forall a b,
 NeonLib.s8 (nl_smax8 a b) = Z.max (NeonLib.s8 a) (NeonLib.s8 b).
Proof.
 intros. unfold nl_smax8. destruct (NeonLib.s8 a <? NeonLib.s8 b) eqn:E.
 - apply Z.ltb_lt in E. rewrite Z.max_r by lia. reflexivity.
 - apply Z.ltb_ge in E. rewrite Z.max_l by lia. reflexivity.
Qed.
Definition c29_q16 lo hi X := n_vminq_s8 (n_vmaxq_s8 (n_vld1q_s8 X)
 (n_vdupq_n_s8 lo)) (n_vdupq_n_s8 hi).
Definition c29_d8 lo hi X := n_vmax_s8 (n_vmin_s8 (n_vld1_s8 X)
 (n_vget_low_s8 (n_vdupq_n_s8 hi))) (n_vget_low_s8 (n_vdupq_n_s8 lo)).
Lemma c29_q16_lane : forall lo hi X j,
 -128 <= lo <= hi -> hi <= 127 -> 0 <= j < 16 ->
 NeonLib.s8 (lane j (c29_q16 lo hi X)) = c29_clamp lo hi (RvvModel.s8 (Znth j X 0)).
Proof.
 intros. unfold c29_q16,n_vminq_s8,n_vmaxq_s8,n_vld1q_s8,n_vdupq_n_s8,map2,rep,lane.
 repeat rewrite Znth_ngen by lia.
 rewrite c29_nread_min,c29_nread_max,!c29_nread_wrap.
 rewrite (c29_s8_small lo),(c29_s8_small hi) by lia. reflexivity.
Qed.
Lemma c29_d8_lane : forall lo hi X j,
 -128 <= lo <= hi -> hi <= 127 -> 0 <= j < 8 ->
 NeonLib.s8 (lane j (c29_d8 lo hi X)) = c29_clamp lo hi (RvvModel.s8 (Znth j X 0)).
Proof.
 intros. unfold c29_d8,n_vmin_s8,n_vmax_s8,n_vld1_s8,n_vdupq_n_s8,n_vget_low_s8,map2,rep,lane.
 repeat rewrite Znth_ngen by lia.
 rewrite c29_nread_max,c29_nread_min,!c29_nread_wrap.
 rewrite (c29_s8_small lo),(c29_s8_small hi) by lia. apply c29_order. lia.
Qed.
Lemma c29_q16_store : forall lo hi X,
 -128 <= lo <= hi -> hi <= 127 ->
 n_vst1q_s8 (c29_q16 lo hi X) = c29_out lo hi 16 X.
Proof.
 intros. unfold n_vst1q_s8,c29_out.
 apply (proj2 (list_eq_ext _ _ 0)). split.
 - rewrite Zlength_ngen,Zlength_vgen by lia. reflexivity.
 - intros j Hj. rewrite Zlength_ngen in Hj by lia.
   rewrite Znth_ngen,Znth_vgen by lia. apply c29_q16_lane;lia.
Qed.
Lemma c29_d8_store : forall lo hi X,
 -128 <= lo <= hi -> hi <= 127 ->
 n_vst1_s8 (c29_d8 lo hi X) = c29_out lo hi 8 X.
Proof.
 intros. unfold n_vst1_s8,c29_out.
 apply (proj2 (list_eq_ext _ _ 0)). split.
 - rewrite Zlength_ngen,Zlength_vgen by lia. reflexivity.
 - intros j Hj. rewrite Zlength_ngen in Hj by lia.
   rewrite Znth_ngen,Znth_vgen by lia. apply c29_d8_lane;lia.
Qed.

Lemma c29_mod_div : forall x a b, 0 < a -> 0 < b ->
 (x mod (a*b))/a = (x/a) mod b.
Proof.
 intros. rewrite Z.rem_mul_r by lia.
 rewrite Z.mul_comm. rewrite Z.div_add by lia.
 rewrite Z.div_small by (pose proof (Z.mod_pos_bound x a ltac:(lia));lia). lia.
Qed.
Lemma c29_mod_byte : forall x w j, 0 <= j -> 8*(j+1) <= w ->
 ((x mod 2^w) / 2^(8*j)) mod 256 = (x / 2^(8*j)) mod 256.
Proof.
 intros x w j Hj Hw.
 assert (E : 2^w = 2^(8*j) * 2^(w-8*j)).
 { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
 rewrite E at 1. rewrite c29_mod_div by (apply Z.pow_pos_nonneg;lia).
 symmetry. apply Znumtheory.Zmod_div_mod.
 - lia.
 - apply Z.pow_pos_nonneg;lia.
 - exists (2^(w-8*j-8)).
   replace (w-8*j) with ((w-8*j-8)+8) at 1 by lia.
   rewrite Z.pow_add_r by lia. change (2^8) with 256. reflexivity.
Qed.

Lemma c29_word_store : forall w nb nc V,
 0 < nc -> 0 <= nb -> w = 8*nb -> nb <= Zlength V ->
 Forall (fun x => 0 <= x < 256) V ->
 map NeonLib.s8 (bytes_of w nb (lane 0 (regcast 8 w nc V))) =
 ngen nb (fun j => NeonLib.s8 (lane j V)).
Proof.
 intros w nb nc V Hnc Hnb Hw HV HR.
 apply (proj2 (list_eq_ext _ _ 0)). split.
 - rewrite Zlength_map_Z. unfold bytes_of. rewrite !Zlength_ngen by lia. reflexivity.
 - intros j Hj.
   rewrite Zlength_map_Z in Hj. unfold bytes_of in Hj.
   rewrite Zlength_ngen in Hj by lia.
   rewrite Znth_map_in by (unfold bytes_of;rewrite Zlength_ngen by lia;lia).
   unfold bytes_of. rewrite !Znth_ngen by lia.
   unfold lane,regcast,regsplit. rewrite Znth_ngen by lia.
   rewrite Z.mul_0_r,Z.pow_0_r,Z.div_1_r.
   rewrite c29_mod_byte by lia.
   change (Forall (fun x => 0 <= x < 2^8) V) in HR.
   f_equal. symmetry. apply regbits_lane;auto;lia.
Qed.
Lemma c29_word4 : forall V, 4 <= Zlength V -> Forall (fun x => 0 <= x < 256) V ->
 n_vst1_lane_u32_sb (n_vreinterpret_u32_s8 V) 0 = ngen 4 (fun j => NeonLib.s8 (lane j V)).
Proof.
 intros. unfold n_vst1_lane_u32_sb,n_vst1_lane_u32,n_vreinterpret_u32_s8.
 apply c29_word_store;lia || assumption.
Qed.
Lemma c29_word2 : forall V, 2 <= Zlength V -> Forall (fun x => 0 <= x < 256) V ->
 n_vst1_lane_u16_sb (n_vreinterpret_u16_s8 V) 0 = ngen 2 (fun j => NeonLib.s8 (lane j V)).
Proof.
 intros. unfold n_vst1_lane_u16_sb,n_vst1_lane_u16,n_vreinterpret_u16_s8.
 apply c29_word_store;lia || assumption.
Qed.
Lemma c29_d8_bits : forall lo hi X, Forall (fun x => 0 <= x < 256) (c29_d8 lo hi X).
Proof.
 intros. unfold c29_d8,n_vmax_s8,map2,ngen. apply Forall_forall.
 intros x Hx. apply in_map_iff in Hx as [j [<- Hj]]. apply in_Zseq0 in Hj. change (0 <= j < 8) in Hj.
 unfold lane,n_vmin_s8,n_vld1_s8,n_vget_low_s8,n_vdupq_n_s8,map2,rep.
 repeat (unfold lane; rewrite Znth_ngen by lia).
 unfold nl_smin8,nl_smax8.
 repeat match goal with |- context[if ?b then _ else _] => destruct b end;
 apply w8_range.
Qed.
Lemma c29_d8_length : forall lo hi X, Zlength (c29_d8 lo hi X) = 8.
Proof. intros. unfold c29_d8,n_vmax_s8,map2. apply Zlength_ngen;lia. Qed.
Lemma c29_ext_prefix : forall V n j, 0 <= n <= 7 -> 0 <= j -> j+n < 8 ->
 lane j (n_vext_s8 V V n) = lane (j+n) V.
Proof.
 intros. unfold n_vext_s8,lane. rewrite Znth_ngen by lia.
 destruct (j+n <? 8) eqn:E;[reflexivity|apply Z.ltb_ge in E;lia].
Qed.
Lemma c29_ext_bits : forall V n, 0 <= n <= 7 -> Zlength V = 8 ->
 Forall (fun x => 0 <= x < 256) V ->
 Forall (fun x => 0 <= x < 256) (n_vext_s8 V V n).
Proof.
 intros V n Hn HL HR. unfold n_vext_s8,ngen. apply Forall_forall.
 intros x Hx. apply in_map_iff in Hx as [j [<- Hj]]. apply in_Zseq0 in Hj. change (0 <= j < 8) in Hj.
 destruct (j+n <? 8) eqn:E; [apply Z.ltb_lt in E|apply Z.ltb_ge in E];
 unfold lane;apply Znth_range with (lo:=0) (hi:=256);auto;lia.
Qed.
Lemma c29_ext_length : forall V n, Zlength (n_vext_s8 V V n) = 8.
Proof. intros. unfold n_vext_s8. apply Zlength_ngen;lia. Qed.

Definition c29_slice lo hi X off nb :=
 ngen nb (fun j => c29_clamp lo hi (RvvModel.s8 (Znth (j+off) X 0))).
Lemma c29_tail4 : forall lo hi X, -128 <= lo <= hi -> hi <= 127 ->
 n_vst1_lane_u32_sb (n_vreinterpret_u32_s8 (c29_d8 lo hi X)) 0 = c29_slice lo hi X 0 4.
Proof.
 intros. rewrite c29_word4; [|rewrite c29_d8_length;lia|apply c29_d8_bits].
 unfold c29_slice. apply ngen_ext. intros j Hj. rewrite Z.add_0_r.
 apply c29_d8_lane;lia.
Qed.
Lemma c29_tail2 : forall lo hi X, -128 <= lo <= hi -> hi <= 127 ->
 n_vst1_lane_u16_sb (n_vreinterpret_u16_s8 (c29_d8 lo hi X)) 0 = c29_slice lo hi X 0 2.
Proof.
 intros. rewrite c29_word2; [|rewrite c29_d8_length;lia|apply c29_d8_bits].
 unfold c29_slice. apply ngen_ext. intros j Hj. rewrite Z.add_0_r.
 apply c29_d8_lane;lia.
Qed.
Lemma c29_tail2_after4 : forall lo hi X, -128 <= lo <= hi -> hi <= 127 ->
 n_vst1_lane_u16_sb (n_vreinterpret_u16_s8
 (n_vext_s8 (c29_d8 lo hi X) (c29_d8 lo hi X) 4)) 0 = c29_slice lo hi X 4 2.
Proof.
 intros. rewrite c29_word2.
 - unfold c29_slice. apply ngen_ext. intros j Hj.
   rewrite c29_ext_prefix by lia. apply c29_d8_lane;lia.
 - rewrite c29_ext_length;lia.
 - apply c29_ext_bits;[lia|apply c29_d8_length|apply c29_d8_bits].
Qed.
Lemma c29_tail1 : forall lo hi X, -128 <= lo <= hi -> hi <= 127 ->
 n_vst1_lane_s8 (c29_d8 lo hi X) 0 = c29_slice lo hi X 0 1.
Proof.
 intros. change ([NeonLib.s8 (lane 0 (c29_d8 lo hi X))] =
 [c29_clamp lo hi (RvvModel.s8 (Znth 0 X 0))]).
 f_equal. apply c29_d8_lane;lia.
Qed.
Lemma c29_tail1_after2 : forall lo hi X, -128 <= lo <= hi -> hi <= 127 ->
 n_vst1_lane_s8 (n_vext_s8 (c29_d8 lo hi X) (c29_d8 lo hi X) 2) 0 = c29_slice lo hi X 2 1.
Proof.
 intros. change ([NeonLib.s8 (lane 0 (n_vext_s8 (c29_d8 lo hi X) (c29_d8 lo hi X) 2))] =
 [c29_clamp lo hi (RvvModel.s8 (Znth 2 X 0))]).
 rewrite c29_ext_prefix by lia. f_equal. apply c29_d8_lane;lia.
Qed.
Lemma c29_tail1_after4 : forall lo hi X, -128 <= lo <= hi -> hi <= 127 ->
 n_vst1_lane_s8 (n_vext_s8 (c29_d8 lo hi X) (c29_d8 lo hi X) 4) 0 = c29_slice lo hi X 4 1.
Proof.
 intros. change ([NeonLib.s8 (lane 0 (n_vext_s8 (c29_d8 lo hi X) (c29_d8 lo hi X) 4))] =
 [c29_clamp lo hi (RvvModel.s8 (Znth 4 X 0))]).
 rewrite c29_ext_prefix by lia. f_equal. apply c29_d8_lane;lia.
Qed.
Lemma c29_tail1_after6 : forall lo hi X, -128 <= lo <= hi -> hi <= 127 ->
 n_vst1_lane_s8 (n_vext_s8
  (n_vext_s8 (c29_d8 lo hi X) (c29_d8 lo hi X) 4)
  (n_vext_s8 (c29_d8 lo hi X) (c29_d8 lo hi X) 4) 2) 0 = c29_slice lo hi X 6 1.
Proof.
 intros. change ([NeonLib.s8 (lane 0 (n_vext_s8
  (n_vext_s8 (c29_d8 lo hi X) (c29_d8 lo hi X) 4)
  (n_vext_s8 (c29_d8 lo hi X) (c29_d8 lo hi X) 4) 2))] =
 [c29_clamp lo hi (RvvModel.s8 (Znth 6 X 0))]).
 rewrite !c29_ext_prefix by lia. f_equal. apply c29_d8_lane;lia.
Qed.
Lemma c29_slice_window : forall lo hi L k off nb,
 0 <= k -> 0 <= off -> 0 <= nb -> off+nb <= 8 -> k+8 <= Zlength L ->
 c29_slice lo hi (win_get k 8 L) off nb =
 c29_out lo hi nb (sublist (k+off) (k+off+nb) L).
Proof.
 intros. unfold c29_slice,c29_out.
 apply (proj2 (list_eq_ext _ _ 0)). split.
 - rewrite Zlength_ngen,Zlength_vgen by lia. reflexivity.
 - intros j Hj. rewrite Zlength_ngen in Hj by lia.
   rewrite Znth_ngen,Znth_vgen by lia. unfold win_get.
   rewrite !Znth_sublist by lia.
   replace (j+off+k) with (j+(k+off)) by lia. reflexivity.
Qed.
Lemma c29_q16_raw : forall lo hi X, -128 <= lo <= hi -> hi <= 127 ->
 n_vst1q_s8 (n_vminq_s8 (n_vmaxq_s8 (n_vld1q_s8 X) (n_vdupq_n_s8 lo)) (n_vdupq_n_s8 hi)) = c29_out lo hi 16 X.
Proof. intros. apply c29_q16_store;assumption. Qed.
