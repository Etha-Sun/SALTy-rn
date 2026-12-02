(* One 8-lane step of the scalar-slope AVX2 qu8 prelu kernels (vpreluc, vrpreluc): list form of the QCP verification
   conditions; lane j of the packed output = preluc_elem / rpreluc_elem on lane j of the input (LaneAll theorems). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From X86Lib Require X86Base X86Lib.
From PreluSpec Require Import FloatComm FloatLane PreluLane AddMulRel AddRel LaneAll PreluSpec UCharFacts VcFacts X86Chunk X86Prelu.
Import ListNotations.
Local Open Scope Z_scope.

Lemma preluc_cat : forall zpa sl zpo pm nm mn mx (A : list Z) a b c, 0 <= a <= b -> b <= c <= Zlength A ->
  preluc_list zpa sl zpo pm nm mn mx (sublist a c A) =
  preluc_list zpa sl zpo pm nm mn mx (sublist a b A) ++ preluc_list zpa sl zpo pm nm mn mx (sublist b c A).
Proof. intros. rewrite (sublist_split a c b A) by lia. apply preluc_list_app. Qed.

Lemma rpreluc_cat : forall zpa sl zpo pm nm mn mx (A : list Z) a b c, 0 <= a <= b -> b <= c <= Zlength A ->
  rpreluc_list zpa sl zpo pm nm mn mx (sublist a c A) =
  rpreluc_list zpa sl zpo pm nm mn mx (sublist a b A) ++ rpreluc_list zpa sl zpo pm nm mn mx (sublist b c A).
Proof. intros. rewrite (sublist_split a c b A) by lia. apply rpreluc_list_app. Qed.

Theorem x86_chunk_vpreluc_n : forall zpa sl zpo pm nm mn mx (A : list Z) i n (VA R Rb : list Z),
  uint8_list A -> 0 <= i -> i + 8 <= Zlength A -> 0 <= n <= 8 ->
  (forall j, 0 <= j < 8 -> Znth j VA 0 = Znth (i + j) A 0) ->
  X86Lib.R_mm256_mul_ps
    (X86Lib.x86_mm256_cvtepi32_ps (X86Lib.x86_mm256_blendv_epi8 (xv_sub VA zpa)
       (X86Lib.x86_mm256_mullo_epi32 (xv_sub VA zpa) (X86Lib.x86_mm256_set1_epi32 sl)) (xv_cmp (xv_sub VA zpa))))
    (X86Lib.x86_mm256_blendv_ps (X86Lib.x86_mm256_set1_ps pm) (X86Lib.x86_mm256_set1_ps nm)
       (X86Lib.x86_mm256_castsi256_ps (xv_cmp (xv_sub VA zpa)))) R ->
  X86Lib.R_mm256_add_ps
    (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps R (X86Lib.x86_mm256_set1_ps (Z_to_fp32 (mn - zpo))))
       (X86Lib.x86_mm256_set1_ps (Z_to_fp32 (mx - zpo))))
    (X86Lib.x86_mm256_set1_epi32 1262485504) Rb ->
  sublist 0 n (x86_pack8 (X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 (1262485504 - zpo)))) =
  preluc_list zpa sl zpo pm nm mn mx (sublist i (i + n) A).
Proof.
  intros zpa sl zpo pm nm mn mx A i n VA R Rb UA Hi HA Hn HVA [HLR Hmul] [HLRb Hadd].
  apply preluc_list_ext.
  - rewrite Zlength_sublist by (rewrite Zlength_xv_pack; lia). rewrite Zlength_sublist by lia. lia.
  - intros j Hj. rewrite Zlength_sublist in Hj by lia.
    rewrite !Znth_sublist by (try rewrite Zlength_xv_pack; lia).
    rewrite Z.add_0_r.
    rewrite pack_lane by lia.
    specialize (Hmul j ltac:(lia)). specialize (Hadd j ltac:(lia)).
    xlane_h Hmul. xlane_h Hadd.
    rewrite (HVA j ltac:(lia)) in Hmul.
    rewrite u32_mg in Hadd.
    replace (j + i) with (i + j) by lia.
    pose proof (uint8_list_nth A (i + j) UA ltac:(lia)) as Ha.
    destruct (clamp_facts mn zpo) as [I1 N1]. destruct (clamp_facts mx zpo) as [I2 N2].
    unfold preluc_elem, clampb.
    exact (lane_vpreluc zpa sl zpo (R.bits32 pm) (R.bits32 nm) (R.bits32 (Z_to_fp32 (mn - zpo))) (R.bits32 (Z_to_fp32 (mx - zpo)))
             (Znth (i + j) A 0) (Znth j R 0) (Znth j Rb 0) ltac:(lia)
             (bits_inr pm) (bits_inr nm) I1 I2 N1 N2 Hmul Hadd).
Qed.

Theorem x86_chunk_vrpreluc_n : forall zpa sl zpo rpm nm mn mx (A : list Z) i n (VA R Rb : list Z),
  uint8_list A -> 0 <= i -> i + 8 <= Zlength A -> 0 <= n <= 8 ->
  (forall j, 0 <= j < 8 -> Znth j VA 0 = Znth (i + j) A 0) ->
  X86Lib.R_mm256_mul_ps
    (X86Lib.x86_mm256_cvtepi32_ps (X86Lib.x86_mm256_blendv_epi8 (X86Lib.x86_mm256_set1_epi32 sl)
       (X86Lib.x86_mm256_mullo_epi32 (xv_sub VA zpa) (X86Lib.x86_mm256_set1_epi32 sl))
       (X86Lib.x86_mm256_cmpgt_epi32 X86Lib.x86_mm256_setzero_si256 (X86Lib.x86_mm256_set1_epi32 sl))))
    (X86Lib.x86_mm256_blendv_ps (X86Lib.x86_mm256_set1_ps rpm) (X86Lib.x86_mm256_set1_ps nm)
       (X86Lib.x86_mm256_castsi256_ps
          (X86Lib.x86_mm256_cmpgt_epi32 X86Lib.x86_mm256_setzero_si256 (X86Lib.x86_mm256_set1_epi32 sl)))) R ->
  X86Lib.R_mm256_add_ps
    (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps R (X86Lib.x86_mm256_set1_ps (Z_to_fp32 (mn - zpo))))
       (X86Lib.x86_mm256_set1_ps (Z_to_fp32 (mx - zpo))))
    (X86Lib.x86_mm256_set1_epi32 1262485504) Rb ->
  sublist 0 n (x86_pack8 (X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 (1262485504 - zpo)))) =
  rpreluc_list zpa sl zpo rpm nm mn mx (sublist i (i + n) A).
Proof.
  intros zpa sl zpo rpm nm mn mx A i n VA R Rb UA Hi HA Hn HVA [HLR Hmul] [HLRb Hadd].
  apply rpreluc_list_ext.
  - rewrite Zlength_sublist by (rewrite Zlength_xv_pack; lia). rewrite Zlength_sublist by lia. lia.
  - intros j Hj. rewrite Zlength_sublist in Hj by lia.
    rewrite !Znth_sublist by (try rewrite Zlength_xv_pack; lia).
    rewrite Z.add_0_r.
    rewrite pack_lane by lia.
    specialize (Hmul j ltac:(lia)). specialize (Hadd j ltac:(lia)).
    xlane_h Hmul. xlane_h Hadd.
    rewrite (HVA j ltac:(lia)) in Hmul.
    rewrite u32_mg in Hadd.
    replace (j + i) with (i + j) by lia.
    pose proof (uint8_list_nth A (i + j) UA ltac:(lia)) as Ha.
    destruct (clamp_facts mn zpo) as [I1 N1]. destruct (clamp_facts mx zpo) as [I2 N2].
    unfold rpreluc_elem, clampb.
    exact (lane_vrpreluc zpa sl zpo (R.bits32 rpm) (R.bits32 nm) (R.bits32 (Z_to_fp32 (mn - zpo))) (R.bits32 (Z_to_fp32 (mx - zpo)))
             (Znth (i + j) A 0) (Znth j R 0) (Znth j Rb 0) ltac:(lia)
             (bits_inr rpm) (bits_inr nm) I1 I2 N1 N2 Hmul Hadd).
Qed.

