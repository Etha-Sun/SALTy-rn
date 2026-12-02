(* Lane facts of the x86 library functions used by the qu8 prelu AVX2 kernels: byte loads / zero extension, and the final
   _mm_packs_epi32 / _mm_packus_epi16 / store of 8 bytes, one lane at a time. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From X86Lib Require X86Base X86Lib.
From PreluSpec Require Import FloatLane PreluLane.
Local Open Scope Z_scope.

Lemma byte_pk4 : forall b0 b1 b2 b3, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  X.byte (X.pk4 b0 b1 b2 b3) 0 = b0 /\ X.byte (X.pk4 b0 b1 b2 b3) 1 = b1 /\
  X.byte (X.pk4 b0 b1 b2 b3) 2 = b2 /\ X.byte (X.pk4 b0 b1 b2 b3) 3 = b3.
Proof.
  intros b0 b1 b2 b3 H0 H1 H2 H3. unfold X.byte, X.pk4.
  rewrite !(Z.mod_small b0), !(Z.mod_small b1), !(Z.mod_small b2), !(Z.mod_small b3) by lia.
  change (256 ^ 0) with 1. change (256 ^ 1) with 256. change (256 ^ 2) with 65536. change (256 ^ 3) with 16777216.
  rewrite Z.div_1_r.
  repeat split.
  - symmetry. apply Z.mod_unique with (q := b1 + 256 * b2 + 65536 * b3); lia.
  - rewrite <- (Z.div_unique (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) 256 (b1 + 256 * b2 + 65536 * b3) b0) by lia.
    symmetry. apply Z.mod_unique with (q := b2 + 256 * b3); lia.
  - rewrite <- (Z.div_unique (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) 65536 (b2 + 256 * b3) (b0 + 256 * b1)) by lia.
    symmetry. apply Z.mod_unique with (q := b3); lia.
  - rewrite <- (Z.div_unique (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) 16777216 b3 (b0 + 256 * b1 + 65536 * b2)) by lia.
    apply Z.mod_small; lia.
Qed.

(* ---- byte window T read at offset i (x86_word_b, as the library's memory contracts deliver it) *)
Lemma word_b_byte : forall T i r, (forall q, 0 <= q < Zlength T -> 0 <= Znth q T 0 < 256) -> 0 <= i -> i + 4 <= Zlength T -> 0 <= r < 4 ->
  X.byte (X86Lib.x86_word_b T i) r = Znth (i + r) T 0.
Proof.
  intros T i r HT Hi Hl Hr. unfold X86Lib.x86_word_b.
  pose proof (HT i ltac:(lia)) as H0. pose proof (HT (i + 1) ltac:(lia)) as H1.
  pose proof (HT (i + 2) ltac:(lia)) as H2. pose proof (HT (i + 3) ltac:(lia)) as H3.
  destruct (byte_pk4 _ _ _ _ H0 H1 H2 H3) as [B0 [B1 [B2 B3]]].
  assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3) as [-> | [-> | [-> | ->]]] by lia.
  - rewrite B0. replace (i + 0) with i by lia. reflexivity.
  - rewrite B1. reflexivity.
  - rewrite B2. reflexivity.
  - rewrite B3. reflexivity.
Qed.

Lemma cvt8_lane : forall T i j, (forall q, 0 <= q < Zlength T -> 0 <= Znth q T 0 < 256) -> 0 <= i -> i + 8 <= Zlength T -> 0 <= j < 8 ->
  Znth j (X86Lib.x86_mm256_cvtepu8_epi32 (X86Lib.x86_mm_loadl_epi64_b T i)) 0 = Znth (i + j) T 0.
Proof.
  intros T i j HT Hi Hl Hj. unfold X86Lib.x86_mm256_cvtepu8_epi32.
  rewrite X.Znth_agen by lia.
  assert (Hq : (j / 4 = 0 \/ j / 4 = 1)) by (assert (0 <= j / 4 < 2) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]); lia).
  unfold X86Lib.x86_mm_loadl_epi64_b.
  rewrite X.Znth_agen by (destruct Hq as [E | E]; rewrite E; lia).
  assert (Hlt : j / 4 <? 2 = true) by (apply Z.ltb_lt; destruct Hq as [E | E]; rewrite E; lia).
  rewrite Hlt.
  assert (Hm : 0 <= j mod 4 < 4) by (apply Z.mod_pos_bound; lia).
  rewrite (word_b_byte T (i + 4 * (j / 4)) (j mod 4) HT ltac:(lia) ltac:(destruct Hq as [E | E]; rewrite E; lia) Hm).
  f_equal. pose proof (Z.div_mod j 4 ltac:(lia)). lia.
Qed.

(* ---- the output side: _mm_packs_epi32 (low half, high half) ; _mm_packus_epi16 (x, x) ; store of the low 8 bytes *)
Definition x86_pack8 (V : list Z) : list Z :=
  let pk := X86Lib.x86_mm_packs_epi32 (X86Lib.x86_mm256_castsi256_si128 V) (X86Lib.x86_mm256_extracti128_si256 V 1) in
  X86Lib.x86_store_bytes_u (X86Lib.x86_mm_packus_epi16 pk pk) 8.

Lemma sat16_range : forall x, -32768 <= X.sat16 x <= 32767.
Proof. intros. unfold X.sat16. lia. Qed.

Lemma s16_pk_half : forall h, -32768 <= h <= 32767 -> X.s16 (h mod 65536) = h.
Proof.
  intros h H. unfold X.s16.
  destruct (Z_le_dec 0 h) as [P | P].
  - rewrite Z.mod_small by lia. destruct (h <? 32768) eqn:E; [reflexivity | apply Z.ltb_ge in E; lia].
  - assert (E : h mod 65536 = h + 65536).
    { symmetry. apply Z.mod_unique with (q := -1); lia. }
    rewrite E. destruct (h + 65536 <? 32768) eqn:E2; [apply Z.ltb_lt in E2; lia | lia].
Qed.

Lemma half_pk2 : forall h0 h1, X.half (X.pk2 h0 h1) 0 = h0 mod 65536 /\ X.half (X.pk2 h0 h1) 1 = h1 mod 65536.
Proof.
  intros h0 h1. unfold X.half, X.pk2.
  change (65536 ^ 0) with 1. change (65536 ^ 1) with 65536. rewrite Z.div_1_r.
  assert (A0 : 0 <= h0 mod 65536 < 65536) by (apply Z.mod_pos_bound; lia).
  assert (A1 : 0 <= h1 mod 65536 < 65536) by (apply Z.mod_pos_bound; lia).
  split.
  - rewrite (Z.mul_comm 65536 (h1 mod 65536)), Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity.
  - rewrite <- (Z.div_unique (h0 mod 65536 + 65536 * (h1 mod 65536)) 65536 (h1 mod 65536) (h0 mod 65536)) by lia.
    rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma packs_lane : forall V j, Zlength V = 8 -> 0 <= j < 4 ->
  Znth j (X86Lib.x86_mm_packs_epi32 (X86Lib.x86_mm256_castsi256_si128 V) (X86Lib.x86_mm256_extracti128_si256 V 1)) 0 =
  X.pk2 (X.sat16 (X.s32 (Znth (2 * j) V 0))) (X.sat16 (X.s32 (Znth (2 * j + 1) V 0))).
Proof.
  intros V j HV Hj. unfold X86Lib.x86_mm_packs_epi32 at 1. rewrite X.Znth_agen by lia.
  unfold X86Lib.x86_mm256_castsi256_si128, X86Lib.x86_mm256_extracti128_si256.
  assert (Hc : j = 0 \/ j = 1 \/ j = 2 \/ j = 3) by lia.
  destruct Hc as [-> | [-> | [-> | ->]]]; cbv zeta beta;
    repeat (rewrite X.Znth_agen by lia); reflexivity.
Qed.

Lemma pk_byte_lane : forall pk k, 0 <= k < 8 ->
  X.byte (Znth (k / 4) (X86Lib.x86_mm_packus_epi16 pk pk) 0) (k mod 4) =
  X.sat_u8 (X.s16 (X.half (Znth (k / 2) pk 0) (k mod 2))).
Proof.
  intros pk k Hk. unfold X86Lib.x86_mm_packus_epi16.
  assert (Hq : 0 <= k / 4 < 4) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  rewrite X.Znth_agen by lia. cbv zeta beta.
  assert (Hc : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) by lia.
  assert (HR : forall x, 0 <= X.sat_u8 x < 256) by (intros; unfold X.sat_u8; lia).
  destruct Hc as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
    (rewrite (proj1 (byte_pk4 _ _ _ _ (HR _) (HR _) (HR _) (HR _))) ||
     rewrite (proj1 (proj2 (byte_pk4 _ _ _ _ (HR _) (HR _) (HR _) (HR _)))) ||
     rewrite (proj1 (proj2 (proj2 (byte_pk4 _ _ _ _ (HR _) (HR _) (HR _) (HR _))))) ||
     rewrite (proj2 (proj2 (proj2 (byte_pk4 _ _ _ _ (HR _) (HR _) (HR _) (HR _)))))); reflexivity.
Qed.

Lemma store_pack_lane : forall V k, Zlength V = 8 -> 0 <= k < 8 ->
  Znth k (x86_pack8 V) 0 = x86_pack_u8 (Znth k V 0).
Proof.
  intros V k HV Hk. unfold x86_pack8, X86Lib.x86_store_bytes_u.
  rewrite X.Znth_agen by lia.
  rewrite pk_byte_lane by lia.
  assert (Hj : 0 <= k / 2 < 4) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  rewrite (packs_lane V (k / 2) HV Hj).
  assert (Hr : k mod 2 = 0 \/ k mod 2 = 1) by (assert (0 <= k mod 2 < 2) by (apply Z.mod_pos_bound; lia); lia).
  assert (Hs : forall x, -32768 <= X.sat16 x <= 32767) by (intros; unfold X.sat16; lia).
  destruct Hr as [Hr | Hr]; rewrite Hr.
  - rewrite (proj1 (half_pk2 _ _)). rewrite (s16_pk_half _ (Hs _)). unfold x86_pack_u8, X.sat_u8.
    pose proof (Z.div_mod k 2 ltac:(lia)) as Hdm.
    replace (2 * (k / 2)) with k by lia. reflexivity.
  - rewrite (proj2 (half_pk2 _ _)). rewrite (s16_pk_half _ (Hs _)). unfold x86_pack_u8, X.sat_u8.
    pose proof (Z.div_mod k 2 ltac:(lia)) as Hdm.
    replace (2 * (k / 2) + 1) with k by lia. reflexivity.
Qed.
