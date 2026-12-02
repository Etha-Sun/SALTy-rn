From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C26 Require Import KernelModel Memory.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma loaded_lane : forall k X R j,
 0 <= k -> 0 <= j < 4 -> k+j < Zlength X ->
 n_vld1q_f32_mix_rel k (some_pre X 3) R ->
 lane j R = NeonLib.bits32 (Znth (k+j) X (NeonLib.of32 0)).
Proof.
 intros k X R j Hk Hj HX HL.
 apply ld1q_f32_mix_lane with (idx:=k) (S:=some_pre X 3); try assumption.
 rewrite (Znth_some_pre X 3 (Zlength X) (k+j) (NeonLib.of32 0)) by lia.
 assert (Hb : (k+j <? Zlength X) = true) by (apply Z.ltb_lt; lia).
 rewrite Hb. reflexivity.
Qed.
Lemma neon_slice : forall k l n X B R S,
 0 <= k -> 0 <= l -> 0 <= n -> l+n <= 4 ->
 k+l+n <= Zlength X -> k+l+n <= Zlength B ->
 n_vld1q_f32_mix_rel k (some_pre X 3) R ->
 n_vld1q_f32_mix_rel k (some_pre B 3) S ->
 sublist l (l+n) (n_vst1q_f32 (n_vminq_f32 R S)) =
 neon_min_values 1 n (sublist (k+l) (Zlength X) X) (sublist (k+l) (Zlength B) B).
Proof.
 intros k l n X B R S Hk Hl Hn H4 HX HB HR HS.
 assert (HV : Zlength (n_vst1q_f32 (n_vminq_f32 R S)) = 4).
 { unfold n_vst1q_f32. apply Zlength_ngen. lia. }
 apply (proj2 (list_eq_ext _ _ (NeonLib.of32 0))). split.
 - rewrite Zlength_sublist, neon_min_values_length by lia. lia.
 - intros j Hj. rewrite Zlength_sublist in Hj by lia.
   rewrite Znth_sublist by lia.
   unfold n_vst1q_f32. rewrite Znth_ngen by lia.
   unfold n_vminq_f32,map2. unfold lane at 1. rewrite Znth_ngen by lia.
   rewrite (loaded_lane k X R (j+l) Hk ltac:(lia) ltac:(lia) HR).
   rewrite (loaded_lane k B S (j+l) Hk ltac:(lia) ltac:(lia) HS).
   rewrite neon_min_values_nth by lia.
   rewrite !Znth_sublist by lia.
   replace (k+(j+l)) with (j+(k+l)) by lia. reflexivity.
Qed.
Lemma neon_extend : forall p k l n X B R S,
 0 <= k -> 0 <= l -> 0 <= n -> l+n <= 4 ->
 k+l+n <= Zlength X -> k+l+n <= Zlength B ->
 n_vld1q_f32_mix_rel k (some_pre X 3) R ->
 n_vld1q_f32_mix_rel k (some_pre B 3) S ->
 FloatArray.full p (k+l) (neon_min_values 1 (k+l) X B) **
 FloatArray.full (p+(k+l)*4) n (sublist l (l+n) (n_vst1q_f32 (n_vminq_f32 R S)))
 |-- FloatArray.full p (k+l+n) (neon_min_values 1 (k+l+n) X B).
Proof.
 intros p k l n X B R S Hk Hl Hn H4 HX HB HR HS.
 rewrite (neon_slice k l n X B R S Hk Hl Hn H4 HX HB HR HS).
 apply join_output_prefix; lia.
Qed.
Lemma store_low_slice : forall V,
 n_vst1_f32 (n_vget_low_f32 V) = sublist 0 2 (n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_lane_low_slice : forall V,
 n_vst1_lane_f32 (n_vget_low_f32 V) 0 = sublist 0 1 (n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_lane_high_slice : forall V,
 n_vst1_lane_f32 (n_vget_high_f32 V) 0 = sublist 2 3 (n_vst1q_f32 V).
Proof. reflexivity. Qed.
