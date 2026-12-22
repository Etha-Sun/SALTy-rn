From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C24 Require Import Model Numeric.
Import ListNotations.
Local Open Scope Z_scope.
Definition neon_slice (n off : Z) (V : list Z) : list fp32 :=
 ngen n (fun j => of32 (lane (off+j) V)).
Lemma slice_length : forall n off V, 0 <= n -> Zlength (neon_slice n off V) = n.
Proof. intros. apply Zlength_ngen;assumption. Qed.
Lemma sqrt_related_zero : forall X, sqrt_related 0 X [].
Proof. intros. split;[reflexivity|intros;lia]. Qed.
(* No NaN, finiteness or sign condition: every lane of the NEON FSQRT model equals the RVV vfsqrt result up to NaN identity. *)
Lemma active_lane : forall k X A j,
 0<=k -> k+4<=Zlength X -> 0<=j<4 -> n_vld1q_f32_mix_rel k (some_all X) A ->
 nan_eqv (bits32 (of32 (lane j (n_vsqrtq_f32 A)))) (rv_fsqrt (bits32 (Znth (k+j) X (of32 0)))).
Proof.
 intros k X A j Hk HX Hj HA.
 apply ld1q_f32_mix_implies_old in HA;try lia. subst A.
 unfold n_vsqrtq_f32,map1,lane,n_vld1q_f32,win_get.
 repeat rewrite Znth_ngen by lia. repeat rewrite Znth_sublist by lia.
 rewrite bits32_of32 by (apply nl_fsqrt_range;apply bits32_range).
 replace (j+k) with (k+j) by lia.
 apply nl_fsqrt_rv. apply bits32_range.
Qed.
Lemma append_neon : forall k n X A Y,
 0<=k -> 0<=n<=4 -> k+4<=Zlength X -> sqrt_related k X Y ->
 n_vld1q_f32_mix_rel k (some_all X) A ->
 sqrt_related (k+n) X (Y ++ neon_slice n 0 (n_vsqrtq_f32 A)).
Proof.
 intros k n X A Y Hk Hn HX [HY HP] HL.
 split;[rewrite Zlength_app,slice_length by lia;lia|].
 intros i Hi. destruct (Z_lt_dec i k).
 - rewrite app_Znth1 by lia. apply HP;lia.
 - rewrite app_Znth2 by lia. rewrite HY.
   unfold neon_slice. rewrite Znth_ngen by lia.
   replace (0+(i-k)) with (i-k) by lia.
   replace i with (k+(i-k)) at 2 by lia.
   apply active_lane;auto;lia.
Qed.
Lemma store4_slice : forall V, n_vst1q_f32 V = neon_slice 4 0 V.
Proof. reflexivity. Qed.
Lemma store2_slice : forall V, n_vst1_f32 (n_vget_low_f32 V) = neon_slice 2 0 V.
Proof. reflexivity. Qed.
Lemma store1_slice : forall V, n_vst1_lane_f32 (n_vget_low_f32 V) 0 = neon_slice 1 0 V.
Proof. reflexivity. Qed.
Lemma store3_slice : forall V,
 n_vst1_f32 (n_vget_low_f32 V) ++ n_vst1_lane_f32 (n_vget_high_f32 V) 0 = neon_slice 3 0 V.
Proof. reflexivity. Qed.
