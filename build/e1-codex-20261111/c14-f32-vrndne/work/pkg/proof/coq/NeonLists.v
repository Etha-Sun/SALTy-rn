From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts NeonLibLengths.
From C14 Require Import NeonLane.
Import ListNotations.
Local Open Scope Z_scope.

Definition magic_vector := n_vreinterpretq_f32_u32 (n_vmovq_n_u32 1258291200).
Definition neon_block R A := n_vbslq_f32
  (n_vorrq_u32 (n_vcaltq_f32 magic_vector R) (n_vmovq_n_u32 2147483648))
  R (n_vsubq_f32 A magic_vector).

Lemma magic_vector_rep : magic_vector = rep 4 1258291200.
Proof. vm_compute. reflexivity. Qed.
Lemma sign_vector_rep : n_vmovq_n_u32 2147483648 = rep 4 2147483648.
Proof. reflexivity. Qed.

Lemma neon_block_lane : forall R A j,
  n_vaddq_f32_rel (n_vabsq_f32 R) magic_vector A -> 0 <= j < 4 ->
  exists swap, lane j (neon_block R A) = neon_lane swap (lane j R).
Proof.
  intros R A j H Hj. apply n_vaddq_f32_rel_iff in H.
  unfold neon_block. destruct H as [H|H]; subst A;
  [exists false | exists true];
  unfold neon_lane; rewrite !magic_vector_rep, sign_vector_rep;
  unfold n_vbslq_f32, n_vorrq_u32, n_vcaltq_f32, n_vsubq_f32,
    n_vaddq_f32, n_vabsq_f32, map1, map2, map3, rep, lane;
  repeat rewrite Znth_ngen by lia; reflexivity.
Qed.

Definition neon_chunk k n X Y := Zlength Y = n /\ forall j, 0 <= j < n ->
  exists swap, Znth j Y (of32 0) = of32 (neon_lane swap (bits32 (Znth (k+j) X (of32 0)))).

Lemma neon_block_chunk : forall k n X R A,
  0 <= k -> k+4 <= Zlength X ->
  n_vld1q_f32_mix_rel k (some_pre X n) R ->
  n_vaddq_f32_rel (n_vabsq_f32 R) magic_vector A ->
  neon_chunk k 4 X (n_vst1q_f32 (neon_block R A)).
Proof.
  intros k n X R A Hk Hlen HL HA. split.
  - unfold n_vst1q_f32. apply Zlength_ngen. lia.
  - intros j Hj. unfold n_vst1q_f32. rewrite Znth_ngen by lia.
    destruct (neon_block_lane R A j HA Hj) as [sw Hsw].
    rewrite Hsw. exists sw. f_equal. f_equal.
    apply ld1q_f32_mix_lane with (idx:=k) (S:=some_pre X n); try assumption.
    rewrite (Znth_some_pre X n (Zlength X) (k+j) (of32 0)) by lia.
    assert (Hb : (k+j <? Zlength X) = true) by (apply Z.ltb_lt; lia).
    rewrite Hb. reflexivity.
Qed.

Lemma neon_values_append : forall k n X Y B,
  0 <= k -> 0 <= n -> neon_values k X Y -> neon_chunk k n X B ->
  neon_values (k+n) X (Y++B).
Proof.
  intros k n X Y B Hk Hn [HY HP] [HB HQ]. split.
  - rewrite Zlength_app, HY, HB. lia.
  - intros j Hj. destruct (Z_lt_dec j k).
    + rewrite app_Znth1 by lia. apply HP. lia.
    + rewrite app_Znth2 by lia. rewrite HY.
      specialize (HQ (j-k) ltac:(lia)).
      replace (k+(j-k)) with j in HQ by lia. exact HQ.
Qed.

Lemma neon_block_chunk_slice : forall k l n u X R A,
  0 <= k -> 0 <= l -> 0 <= n -> l+n <= 4 -> k+l+n <= Zlength X ->
  n_vld1q_f32_mix_rel k (some_pre X u) R ->
  n_vaddq_f32_rel (n_vabsq_f32 R) magic_vector A ->
  neon_chunk (k+l) n X (sublist l (l+n) (n_vst1q_f32 (neon_block R A))).
Proof.
  intros k l n u X R A Hk Hl Hn H4 HX HL HA.
  assert (Hlen : Zlength (n_vst1q_f32 (neon_block R A)) = 4).
  { unfold n_vst1q_f32. apply Zlength_ngen. lia. }
  split.
  - rewrite Zlength_sublist by lia. lia.
  - intros j Hj. rewrite Znth_sublist by lia.
    unfold n_vst1q_f32. rewrite Znth_ngen by lia.
    destruct (neon_block_lane R A (j+l) HA ltac:(lia)) as [sw Hsw].
    rewrite Hsw. exists sw.
    assert (HR : lane (j+l) R = bits32 (Znth (k+(j+l)) X (of32 0))).
    { apply ld1q_f32_mix_lane with (idx:=k) (S:=some_pre X u); try assumption; try lia.
      rewrite (Znth_some_pre X u (Zlength X) (k+(j+l)) (of32 0)) by lia.
      assert (Hb : (k+(j+l) <? Zlength X) = true) by (apply Z.ltb_lt; lia).
      rewrite Hb. reflexivity. }
    rewrite HR. replace (k+(j+l)) with (k+l+j) by lia. reflexivity.
Qed.

Lemma store_low_slice : forall V,
  n_vst1_f32 (n_vget_low_f32 V) = sublist 0 2 (n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_high_slice : forall V,
  n_vst1_f32 (n_vget_high_f32 V) = sublist 2 4 (n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_lane_low_slice : forall V,
  n_vst1_lane_f32 (n_vget_low_f32 V) 0 = sublist 0 1 (n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_lane_high_slice : forall V,
  n_vst1_lane_f32 (n_vget_high_f32 V) 0 = sublist 2 3 (n_vst1q_f32 V).
Proof. reflexivity. Qed.
