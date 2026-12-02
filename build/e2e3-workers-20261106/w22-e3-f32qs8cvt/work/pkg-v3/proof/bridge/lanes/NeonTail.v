(* Chunk lemmas for the NEON kernel proof: the 8-lane / 16-lane result lists that the symbolic execution of the kernel builds
   from the loaded float blocks equal cvt_neon_list of the corresponding slice of the input, and the tail stores
   (vst1_lane_u32 / u16 / s8 with vext shifts) write exactly the first n lanes. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From CvtLanes Require Import LaneBase CvtOps NeonLanes RvvLists NeonLists Chain NeonChain.
Import ListNotations.
Local Open Scope Z_scope.

Definition cvt8 (zp : Z) (sc : fp32) (b0 b1 : list fp32) : list Z :=
  neon_vqmovn_s16_list (neon_vqaddq_s16_list
    (neon_vcombine_s16_list
      (neon_vqmovn_s32_list (neon_vcvtnq_s32_f32_list (neon_vmulq_f32_list (neon_vld1q_f32_list b0) (neon_dup_list (bits32 sc) 4))))
      (neon_vqmovn_s32_list (neon_vcvtnq_s32_f32_list (neon_vmulq_f32_list (neon_vld1q_f32_list b1) (neon_dup_list (bits32 sc) 4)))))
    (neon_dup_list zp 8)).

Lemma Zlength_cvt8 : forall zp sc b0 b1, Zlength (cvt8 zp sc b0 b1) = 8.
Proof. intros. unfold cvt8. autorewrite with nzl. reflexivity. Qed.

Lemma cvt8_lane : forall zp sc b0 b1 j, Zlength b0 = 4 -> Zlength b1 = 4 -> 0 <= j < 8 ->
  Znth j (cvt8 zp sc b0 b1) 0 = cvt_neon_lane zp sc (Znth j (b0 ++ b1) nz0).
Proof.
  intros zp sc b0 b1 j H0 H1 Hj. unfold cvt8.
  rewrite Znth_nqmovn16 by lia. rewrite Znth_nqadd16 by lia. rewrite Znth_ncomb16 by lia.
  rewrite Znth_ndup by lia. unfold cvt_neon_lane.
  destruct (j <? 4) eqn:E.
  - apply Z.ltb_lt in E. rewrite app_Znth1 by lia.
    rewrite Znth_nqmovn32 by lia. rewrite Znth_nvcvtn by lia. rewrite Znth_nvmulq by lia.
    rewrite Znth_nvld1q by lia. rewrite Znth_ndup by lia. rewrite !of32_bits32. reflexivity.
  - apply Z.ltb_ge in E. rewrite app_Znth2 by lia. rewrite H0.
    rewrite Znth_nqmovn32 by lia. rewrite Znth_nvcvtn by lia. rewrite Znth_nvmulq by lia.
    rewrite Znth_nvld1q by lia. rewrite Znth_ndup by lia. rewrite !of32_bits32. reflexivity.
Qed.

Lemma cvt8_eq : forall zp sc (b0 b1 : list fp32), Zlength b0 = 4 -> Zlength b1 = 4 ->
  cvt8 zp sc b0 b1 = cvt_neon_list zp sc (b0 ++ b1).
Proof.
  intros zp sc b0 b1 H0 H1.
  apply (neon_chunk_ext zp sc 8); [lia | apply Zlength_cvt8 | rewrite Zlength_app; lia |].
  intros j Hj. apply cvt8_lane; lia.
Qed.

Lemma cvt_comb8 : forall zp sc (L1 L2 : list fp32), Zlength L1 = 8 -> Zlength L2 = 8 ->
  neon_vcombine_s8_list (cvt_neon_list zp sc L1) (cvt_neon_list zp sc L2) = cvt_neon_list zp sc (L1 ++ L2).
Proof.
  intros zp sc L1 L2 H1 H2.
  assert (Hl1 : Zlength (cvt_neon_list zp sc L1) = 8) by (unfold cvt_neon_list; rewrite Zlength_correct, length_map, <- Zlength_correct; exact H1).
  assert (Hl2 : Zlength (cvt_neon_list zp sc L2) = 8) by (unfold cvt_neon_list; rewrite Zlength_correct, length_map, <- Zlength_correct; exact H2).
  apply (neon_chunk_ext zp sc 16 _ (L1 ++ L2)); [lia | apply Zlength_ncomb8 | rewrite Zlength_app; lia |].
  intros j Hj. rewrite Znth_ncomb8 by lia.
  destruct (j <? 8) eqn:E.
  - apply Z.ltb_lt in E. rewrite app_Znth1 by lia. unfold cvt_neon_list.
    rewrite (Znth_map_poly (cvt_neon_lane zp sc) L1 j 0 nz0) by lia. reflexivity.
  - apply Z.ltb_ge in E. rewrite app_Znth2 by lia. rewrite H1. unfold cvt_neon_list.
    rewrite (Znth_map_poly (cvt_neon_lane zp sc) L2 (j - 8) 0 nz0) by lia. reflexivity.
Qed.

(* the 16-lane chunk of loop 1 *)
Lemma cvt16_eq : forall zp sc (b0 b1 b2 b3 : list fp32),
  Zlength b0 = 4 -> Zlength b1 = 4 -> Zlength b2 = 4 -> Zlength b3 = 4 ->
  neon_vcombine_s8_list (cvt8 zp sc b0 b1) (cvt8 zp sc b2 b3) = cvt_neon_list zp sc (b0 ++ b1 ++ b2 ++ b3).
Proof.
  intros zp sc b0 b1 b2 b3 H0 H1 H2 H3.
  rewrite (cvt8_eq zp sc b0 b1) by assumption. rewrite (cvt8_eq zp sc b2 b3) by assumption.
  rewrite cvt_comb8 by (rewrite Zlength_app; lia). rewrite <- !app_assoc. reflexivity.
Qed.

(* ---------- byte round trips ---------- *)
Lemma sbyte_m256 : forall b, -128 <= b <= 127 -> sbyte (m256 b) = b.
Proof.
  intros b H. unfold sbyte, m256.
  destruct (b mod 256 <? 128) eqn:E.
  - apply Z.ltb_lt in E. Z.to_euclidean_division_equations; lia.
  - apply Z.ltb_ge in E. Z.to_euclidean_division_equations; lia.
Qed.

Lemma u16_rt : forall b0 b1, -128 <= b0 <= 127 -> -128 <= b1 <= 127 -> u16_bytes (pack16 b0 b1) = [b0; b1].
Proof.
  intros b0 b1 H0 H1. unfold u16_bytes, pack16.
  assert (E0 : (m256 b0 + 256 * m256 b1) mod 256 = m256 b0) by (unfold m256; Z.to_euclidean_division_equations; lia).
  assert (E1 : (m256 b0 + 256 * m256 b1) / 256 mod 256 = m256 b1) by (unfold m256; Z.to_euclidean_division_equations; lia).
  rewrite E0, E1, !sbyte_m256 by lia. reflexivity.
Qed.

Lemma u32_rt : forall b0 b1 b2 b3, -128 <= b0 <= 127 -> -128 <= b1 <= 127 -> -128 <= b2 <= 127 -> -128 <= b3 <= 127 ->
  u32_bytes (pack32 b0 b1 b2 b3) = [b0; b1; b2; b3].
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3. unfold u32_bytes, pack32.
  assert (E0 : (m256 b0 + 256 * m256 b1 + 65536 * m256 b2 + 16777216 * m256 b3) mod 256 = m256 b0) by (unfold m256; Z.to_euclidean_division_equations; lia).
  assert (E1 : (m256 b0 + 256 * m256 b1 + 65536 * m256 b2 + 16777216 * m256 b3) / 256 mod 256 = m256 b1) by (unfold m256; Z.to_euclidean_division_equations; lia).
  assert (E2 : (m256 b0 + 256 * m256 b1 + 65536 * m256 b2 + 16777216 * m256 b3) / 65536 mod 256 = m256 b2) by (unfold m256; Z.to_euclidean_division_equations; lia).
  assert (E3 : (m256 b0 + 256 * m256 b1 + 65536 * m256 b2 + 16777216 * m256 b3) / 16777216 mod 256 = m256 b3) by (unfold m256; Z.to_euclidean_division_equations; lia).
  rewrite E0, E1, E2, E3, !sbyte_m256 by lia. reflexivity.
Qed.
