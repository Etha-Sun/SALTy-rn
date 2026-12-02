(* One 8-lane step of the AVX2 qu8 prelu kernels, in the list form produced by the QCP verification conditions
   (library v1.7.0, X-C form): the bytes written by _mm_storeu_si64 equal the PreluSpec lists.
   Pointwise: lane j of the packed output = prelu_elem on lane j of the inputs (LaneAll theorems). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From X86Lib Require X86Base X86Lib.
From PreluSpec Require Import FloatComm FloatLane PreluLane AddMulRel AddRel LaneAll PreluSpec UCharFacts VcFacts X86Chunk.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- vector building blocks of the kernel body *)
Definition xv_load (T : list Z) (i : Z) : list Z := X86Lib.x86_mm256_cvtepu8_epi32 (X86Lib.x86_mm_loadl_epi64_b T i).
Definition xv_load128 (T : list Z) (i : Z) : list Z := X86Lib.x86_mm256_cvtepu8_epi32 (X86Lib.x86_mm_loadu_si128_b T i).
Definition xv_sub (V : list Z) (z : Z) : list Z := X86Lib.x86_mm256_sub_epi32 V (X86Lib.x86_mm256_set1_epi32 z).
Definition xv_cmp (V : list Z) : list Z := X86Lib.x86_mm256_cmpgt_epi32 X86Lib.x86_mm256_setzero_si256 V.

Lemma Zlength_xv_pack : forall V, Zlength (x86_pack8 V) = 8.
Proof. intros. unfold x86_pack8. apply X86Lib.Zlength_x86_store_bytes_u. lia. Qed.

Ltac xlane := unfold xv_load, xv_load128, xv_sub, xv_cmp, X86Lib.x86_mm256_sub_epi32, X86Lib.x86_mm256_set1_epi32,
  X86Lib.x86_mm256_cmpgt_epi32, X86Lib.x86_mm256_setzero_si256, X86Lib.x86_mm256_mullo_epi32,
  X86Lib.x86_mm256_blendv_epi8, X86Lib.x86_mm256_blendv_ps, X86Lib.x86_mm256_cvtepi32_ps, X86Lib.x86_mm256_castsi256_ps,
  X86Lib.x86_mm256_castps_si256, X86Lib.x86_mm256_min_ps, X86Lib.x86_mm256_max_ps, X86Lib.x86_mm256_set1_ps,
  X.lw1, X.lw2, X.lw3;
  repeat rewrite X.Znth_agen by lia.

Lemma xv_load_lane : forall T i j, uint8_list T -> 0 <= i -> i + 8 <= Zlength T -> 0 <= j < 8 ->
  Znth j (xv_load T i) 0 = Znth (i + j) T 0.
Proof.
  intros T i j UT Hi Hl Hj. unfold xv_load. apply cvt8_lane; try lia.
  intros q Hq. pose proof (uint8_list_nth T q UT Hq). lia.
Qed.

Lemma Zlength_xv_pk8 : forall V, Zlength V = 8 -> Zlength (X86Lib.x86_mm256_castps_si256 V) = 8.
Proof. intros. unfold X86Lib.x86_mm256_castps_si256, X.lw1. apply X.Zlength_agen; lia. Qed.

(* the 8-lane float tail common to the three kernels: lane j of x86_pack8 (Rb - K) as a function of the lanes of the mul/add results *)
Lemma pack_lane : forall Rb Kz j, Zlength Rb = 8 -> 0 <= j < 8 ->
  Znth j (x86_pack8 (X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 Kz))) 0 =
  x86_pack_u8 (X.l_sub_epi32 (Znth j Rb 0) (X.u32 Kz)).
Proof.
  intros Rb Kz j HR Hj.
  rewrite store_pack_lane.
  - unfold X86Lib.x86_mm256_sub_epi32, X86Lib.x86_mm256_set1_epi32, X86Lib.x86_mm256_castps_si256, X.lw1, X.lw2.
    repeat rewrite X.Znth_agen by lia. reflexivity.
  - unfold X86Lib.x86_mm256_sub_epi32, X.lw2. apply X.Zlength_agen. lia.
  - lia.
Qed.

Lemma pack_len : forall Rb Kz,
  Zlength (X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 Kz)) = 8.
Proof. intros. unfold X86Lib.x86_mm256_sub_epi32, X.lw2. apply X.Zlength_agen. lia. Qed.

Ltac xlane_h H := unfold xv_sub, xv_cmp, X86Lib.x86_mm256_sub_epi32, X86Lib.x86_mm256_set1_epi32,
  X86Lib.x86_mm256_cmpgt_epi32, X86Lib.x86_mm256_setzero_si256, X86Lib.x86_mm256_mullo_epi32,
  X86Lib.x86_mm256_blendv_epi8, X86Lib.x86_mm256_blendv_ps, X86Lib.x86_mm256_cvtepi32_ps, X86Lib.x86_mm256_castsi256_ps,
  X86Lib.x86_mm256_castps_si256, X86Lib.x86_mm256_min_ps, X86Lib.x86_mm256_max_ps, X86Lib.x86_mm256_set1_ps,
  X.lw1, X.lw2, X.lw3 in H;
  repeat rewrite X.Znth_agen in H by lia.

Lemma u32_mg : X.u32 1262485504 = Mg. Proof. reflexivity. Qed.

Lemma clamp_facts : forall m zpo, inr32 (R.bits32 (Z_to_fp32 (m - zpo))) /\ R.isnan32 (R.bits32 (Z_to_fp32 (m - zpo))) = false.
Proof. intros. split; [apply bits_inr | rewrite bits_nan; apply Z_to_fp32_nonan]. Qed.

(* ---- vprelu *)
Theorem x86_chunk_vprelu : forall zpa zpb zpo pm nm mn mx (A B : list Z) i (R Rb : list Z),
  uint8_list A -> uint8_list B -> 0 <= i -> i + 8 <= Zlength A -> i + 8 <= Zlength B ->
  X86Lib.R_mm256_mul_ps
    (X86Lib.x86_mm256_cvtepi32_ps (X86Lib.x86_mm256_blendv_epi8 (xv_sub (xv_load A i) zpa)
       (X86Lib.x86_mm256_mullo_epi32 (xv_sub (xv_load A i) zpa) (xv_sub (xv_load B i) zpb)) (xv_cmp (xv_sub (xv_load A i) zpa))))
    (X86Lib.x86_mm256_blendv_ps (X86Lib.x86_mm256_set1_ps pm) (X86Lib.x86_mm256_set1_ps nm)
       (X86Lib.x86_mm256_castsi256_ps (xv_cmp (xv_sub (xv_load A i) zpa)))) R ->
  X86Lib.R_mm256_add_ps
    (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps R (X86Lib.x86_mm256_set1_ps (Z_to_fp32 (mn - zpo))))
       (X86Lib.x86_mm256_set1_ps (Z_to_fp32 (mx - zpo))))
    (X86Lib.x86_mm256_set1_epi32 1262485504) Rb ->
  x86_pack8 (X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 (1262485504 - zpo))) =
  prelu_list zpa zpb zpo pm nm mn mx (sublist i (i + 8) A) (sublist i (i + 8) B).
Proof.
  intros zpa zpb zpo pm nm mn mx A B i R Rb UA UB Hi HA HB [HLR Hmul] [HLRb Hadd].
  apply prelu_list_ext.
  - rewrite !Zlength_sublist by lia. lia.
  - rewrite Zlength_sublist by lia. rewrite Zlength_xv_pack. lia.
  - intros j Hj. rewrite Zlength_sublist in Hj by lia.
    rewrite !Znth_sublist by lia.
    rewrite pack_lane by lia.
    specialize (Hmul j ltac:(lia)). specialize (Hadd j ltac:(lia)).
    xlane_h Hmul. xlane_h Hadd.
    rewrite (xv_load_lane A i j UA ltac:(lia) ltac:(lia) ltac:(lia)) in Hmul.
    rewrite (xv_load_lane B i j UB ltac:(lia) ltac:(lia) ltac:(lia)) in Hmul.
    rewrite u32_mg in Hadd.
    replace (j + i) with (i + j) by lia.
    pose proof (uint8_list_nth A (i + j) UA ltac:(lia)) as Ha.
    pose proof (uint8_list_nth B (i + j) UB ltac:(lia)) as Hb.
    destruct (clamp_facts mn zpo) as [I1 N1]. destruct (clamp_facts mx zpo) as [I2 N2].
    unfold prelu_elem, clampb.
    exact (lane_vprelu zpa zpb zpo (R.bits32 pm) (R.bits32 nm) (R.bits32 (Z_to_fp32 (mn - zpo))) (R.bits32 (Z_to_fp32 (mx - zpo)))
             (Znth (i + j) A 0) (Znth (i + j) B 0) (Znth j R 0) (Znth j Rb 0) ltac:(lia) ltac:(lia)
             (bits_inr pm) (bits_inr nm) I1 I2 N1 N2 Hmul Hadd).
Qed.

Theorem x86_chunk_vprelu_n : forall zpa zpb zpo pm nm mn mx (A B : list Z) i n (VA VB R Rb : list Z),
  uint8_list A -> uint8_list B -> 0 <= i -> i + 8 <= Zlength A -> i + 8 <= Zlength B -> 0 <= n <= 8 ->
  (forall j, 0 <= j < 8 -> Znth j VA 0 = Znth (i + j) A 0) ->
  (forall j, 0 <= j < 8 -> Znth j VB 0 = Znth (i + j) B 0) ->
  X86Lib.R_mm256_mul_ps
    (X86Lib.x86_mm256_cvtepi32_ps (X86Lib.x86_mm256_blendv_epi8 (xv_sub VA zpa)
       (X86Lib.x86_mm256_mullo_epi32 (xv_sub VA zpa) (xv_sub VB zpb)) (xv_cmp (xv_sub VA zpa))))
    (X86Lib.x86_mm256_blendv_ps (X86Lib.x86_mm256_set1_ps pm) (X86Lib.x86_mm256_set1_ps nm)
       (X86Lib.x86_mm256_castsi256_ps (xv_cmp (xv_sub VA zpa)))) R ->
  X86Lib.R_mm256_add_ps
    (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps R (X86Lib.x86_mm256_set1_ps (Z_to_fp32 (mn - zpo))))
       (X86Lib.x86_mm256_set1_ps (Z_to_fp32 (mx - zpo))))
    (X86Lib.x86_mm256_set1_epi32 1262485504) Rb ->
  sublist 0 n (x86_pack8 (X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 (1262485504 - zpo)))) =
  prelu_list zpa zpb zpo pm nm mn mx (sublist i (i + n) A) (sublist i (i + n) B).
Proof.
  intros zpa zpb zpo pm nm mn mx A B i n VA VB R Rb UA UB Hi HA HB Hn HVA HVB [HLR Hmul] [HLRb Hadd].
  apply prelu_list_ext.
  - rewrite !Zlength_sublist by lia. lia.
  - rewrite Zlength_sublist by (rewrite Zlength_xv_pack; lia). rewrite Zlength_sublist by lia. lia.
  - intros j Hj. rewrite Zlength_sublist in Hj by lia.
    rewrite !Znth_sublist by (try rewrite Zlength_xv_pack; lia).
    rewrite Z.add_0_r.
    rewrite pack_lane by lia.
    specialize (Hmul j ltac:(lia)). specialize (Hadd j ltac:(lia)).
    xlane_h Hmul. xlane_h Hadd.
    rewrite (HVA j ltac:(lia)) in Hmul. rewrite (HVB j ltac:(lia)) in Hmul.
    rewrite u32_mg in Hadd.
    replace (j + i) with (i + j) by lia.
    pose proof (uint8_list_nth A (i + j) UA ltac:(lia)) as Ha.
    pose proof (uint8_list_nth B (i + j) UB ltac:(lia)) as Hb.
    destruct (clamp_facts mn zpo) as [I1 N1]. destruct (clamp_facts mx zpo) as [I2 N2].
    unfold prelu_elem, clampb.
    exact (lane_vprelu zpa zpb zpo (R.bits32 pm) (R.bits32 nm) (R.bits32 (Z_to_fp32 (mn - zpo))) (R.bits32 (Z_to_fp32 (mx - zpo)))
             (Znth (i + j) A 0) (Znth (i + j) B 0) (Znth j R 0) (Znth j Rb 0) ltac:(lia) ltac:(lia)
             (bits_inr pm) (bits_inr nm) I1 I2 N1 N2 Hmul Hadd).
Qed.

Lemma xv_load128_lane : forall T i j, uint8_list T -> 0 <= i -> i + 8 <= Zlength T -> 0 <= j < 8 ->
  Znth j (xv_load128 T i) 0 = Znth (i + j) T 0.
Proof.
  intros T i j UT Hi Hl Hj. unfold xv_load128, X86Lib.x86_mm256_cvtepu8_epi32.
  rewrite X.Znth_agen by lia.
  assert (Hq : (j / 4 = 0 \/ j / 4 = 1)) by (assert (0 <= j / 4 < 2) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]); lia).
  unfold X86Lib.x86_mm_loadu_si128_b.
  rewrite X.Znth_agen by (destruct Hq as [E | E]; rewrite E; lia).
  assert (Hm : 0 <= j mod 4 < 4) by (apply Z.mod_pos_bound; lia).
  rewrite (word_b_byte T (i + 4 * (j / 4)) (j mod 4)
     (fun q Hq0 => ltac:(pose proof (uint8_list_nth T q UT Hq0); lia)) ltac:(lia) ltac:(destruct Hq as [E | E]; rewrite E; lia) Hm).
  f_equal. pose proof (Z.div_mod j 4 ltac:(lia)). lia.
Qed.

Corollary x86_chunk_vprelu_load : forall zpa zpb zpo pm nm mn mx (A B : list Z) i n (R Rb : list Z),
  uint8_list A -> uint8_list B -> 0 <= i -> i + 8 <= Zlength A -> i + 8 <= Zlength B -> 0 <= n <= 8 ->
  X86Lib.R_mm256_mul_ps
    (X86Lib.x86_mm256_cvtepi32_ps (X86Lib.x86_mm256_blendv_epi8 (xv_sub (xv_load A i) zpa)
       (X86Lib.x86_mm256_mullo_epi32 (xv_sub (xv_load A i) zpa) (xv_sub (xv_load B i) zpb)) (xv_cmp (xv_sub (xv_load A i) zpa))))
    (X86Lib.x86_mm256_blendv_ps (X86Lib.x86_mm256_set1_ps pm) (X86Lib.x86_mm256_set1_ps nm)
       (X86Lib.x86_mm256_castsi256_ps (xv_cmp (xv_sub (xv_load A i) zpa)))) R ->
  X86Lib.R_mm256_add_ps
    (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps R (X86Lib.x86_mm256_set1_ps (Z_to_fp32 (mn - zpo))))
       (X86Lib.x86_mm256_set1_ps (Z_to_fp32 (mx - zpo))))
    (X86Lib.x86_mm256_set1_epi32 1262485504) Rb ->
  sublist 0 n (x86_pack8 (X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 (1262485504 - zpo)))) =
  prelu_list zpa zpb zpo pm nm mn mx (sublist i (i + n) A) (sublist i (i + n) B).
Proof.
  intros. eapply x86_chunk_vprelu_n; try eassumption;
    intros j Hj; apply xv_load_lane; try assumption; lia.
Qed.

Corollary x86_chunk_vprelu_load128 : forall zpa zpb zpo pm nm mn mx (A B : list Z) i n (R Rb : list Z),
  uint8_list A -> uint8_list B -> 0 <= i -> i + 8 <= Zlength A -> i + 8 <= Zlength B -> 0 <= n <= 8 ->
  X86Lib.R_mm256_mul_ps
    (X86Lib.x86_mm256_cvtepi32_ps (X86Lib.x86_mm256_blendv_epi8 (xv_sub (xv_load128 A i) zpa)
       (X86Lib.x86_mm256_mullo_epi32 (xv_sub (xv_load128 A i) zpa) (xv_sub (xv_load128 B i) zpb)) (xv_cmp (xv_sub (xv_load128 A i) zpa))))
    (X86Lib.x86_mm256_blendv_ps (X86Lib.x86_mm256_set1_ps pm) (X86Lib.x86_mm256_set1_ps nm)
       (X86Lib.x86_mm256_castsi256_ps (xv_cmp (xv_sub (xv_load128 A i) zpa)))) R ->
  X86Lib.R_mm256_add_ps
    (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps R (X86Lib.x86_mm256_set1_ps (Z_to_fp32 (mn - zpo))))
       (X86Lib.x86_mm256_set1_ps (Z_to_fp32 (mx - zpo))))
    (X86Lib.x86_mm256_set1_epi32 1262485504) Rb ->
  sublist 0 n (x86_pack8 (X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 (1262485504 - zpo)))) =
  prelu_list zpa zpb zpo pm nm mn mx (sublist i (i + n) A) (sublist i (i + n) B).
Proof.
  intros. eapply x86_chunk_vprelu_n; try eassumption;
    intros j Hj; apply xv_load128_lane; try assumption; lia.
Qed.

Lemma prelu_cat : forall zpa zpb zpo pm nm mn mx (A B : list Z) a b c, 0 <= a <= b -> b <= c <= Zlength A -> Zlength A = Zlength B ->
  prelu_list zpa zpb zpo pm nm mn mx (sublist a c A) (sublist a c B) =
  prelu_list zpa zpb zpo pm nm mn mx (sublist a b A) (sublist a b B) ++ prelu_list zpa zpb zpo pm nm mn mx (sublist b c A) (sublist b c B).
Proof.
  intros zpa zpb zpo pm nm mn mx A B a b c H1 H2 HAB.
  rewrite (sublist_split a c b A) by lia. rewrite (sublist_split a c b B) by lia.
  apply prelu_list_app.
  rewrite (Zlength_sublist a b A) by lia. rewrite (Zlength_sublist a b B) by lia. reflexivity.
Qed.
