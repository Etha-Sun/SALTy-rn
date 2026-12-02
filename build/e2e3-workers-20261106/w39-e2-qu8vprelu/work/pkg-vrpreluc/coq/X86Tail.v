(* The tail of the AVX2 qu8 prelu kernels: partial stores (4 / 2 / 1 bytes) of the packed 8 bytes, as sublists of the
   full 8-byte result; plus the byte-array merge used to reassemble the output. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From X86Lib Require X86Base X86Lib.
From PreluSpec Require Import FloatLane PreluLane X86Chunk MagicConst UCharFacts.
Import ListNotations.
Local Open Scope Z_scope.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma uchar_merge : forall x n m l1 l2, 0 <= n -> 0 <= m ->
  UCharArray.full x n l1 ** UCharArray.full (x + n) m l2 |-- UCharArray.full x (n + m) (l1 ++ l2).
Proof.
  intros x n m l1 l2 Hn Hm.
  pose proof (UCharArray.full_merge_to_full x n (n + m) l1 l2 ltac:(lia)) as H.
  replace (n + m - n) with m in H by lia.
  unfold StoreUCharAsElement.sizeA in H. rewrite sizeof_uchar in H.
  replace (n * 1) with n in H by lia. exact H.
Qed.

Definition x86_pk4 (V : list Z) : list Z :=
  X86Lib.x86_mm_packus_epi16 (X86Lib.x86_mm_packs_epi32 (X86Lib.x86_mm256_castsi256_si128 V) (X86Lib.x86_mm256_extracti128_si256 V 1))
                             (X86Lib.x86_mm_packs_epi32 (X86Lib.x86_mm256_castsi256_si128 V) (X86Lib.x86_mm256_extracti128_si256 V 1)).

Lemma x86_pack8_pk4 : forall V, x86_pack8 V = X86Lib.x86_store_bytes_u (x86_pk4 V) 8. Proof. reflexivity. Qed.

Lemma pk4_inr : forall a b c d, inr32 (X.pk4 a b c d).
Proof.
  intros. unfold inr32, X.pk4.
  assert (0 <= a mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (0 <= b mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (0 <= c mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (0 <= d mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  lia.
Qed.

Lemma pk4_lanes : forall V j, 0 <= j < 4 -> inr32 (Znth j (x86_pk4 V) 0).
Proof.
  intros V j Hj. unfold x86_pk4, X86Lib.x86_mm_packus_epi16. rewrite X.Znth_agen by lia. apply pk4_inr.
Qed.

Lemma Zlength_pk4 : forall V, Zlength (x86_pk4 V) = 4.
Proof. intros. unfold x86_pk4. apply X86Lib.Zlength_x86_mm_packus_epi16. Qed.

Lemma sb_lane : forall P n k, 0 <= n -> 0 <= k < n -> Znth k (X86Lib.x86_store_bytes_u P n) 0 = X.byte (Znth (k / 4) P 0) (k mod 4).
Proof. intros. unfold X86Lib.x86_store_bytes_u. rewrite X.Znth_agen by lia. reflexivity. Qed.

Lemma sb_prefix : forall P n, 0 <= n <= 8 -> X86Lib.x86_store_bytes_u P n = sublist 0 n (X86Lib.x86_store_bytes_u P 8).
Proof.
  intros P n Hn. apply (X.list_ext_Z _ _ n).
  - apply X86Lib.Zlength_x86_store_bytes_u. lia.
  - rewrite Zlength_sublist by (rewrite X86Lib.Zlength_x86_store_bytes_u; lia). lia.
  - intros j Hj. rewrite sb_lane by lia.
    rewrite Znth_sublist by (try rewrite X86Lib.Zlength_x86_store_bytes_u; lia).
    rewrite Z.add_0_r. rewrite sb_lane by lia. reflexivity.
Qed.

Section tail_pieces.
Variable P : list Z.
Hypothesis LP : Zlength P = 4.
Hypothesis RP : forall j, 0 <= j < 4 -> inr32 (Znth j P 0).

Lemma srli64_32_0 : Znth 0 (X86Lib.x86_mm_srli_epi64 P 32) 0 = Znth 1 P 0.
Proof.
  unfold X86Lib.x86_mm_srli_epi64. rewrite X.Znth_agen by lia. cbv zeta.
  change (0 / 2) with 0. change (2 * 0) with 0. change (2 * 0 + 1) with 1. change (0 mod 2 =? 0) with true. change (32 <? 64) with true.
  cbv iota. pose proof (RP 0 ltac:(lia)) as H0. pose proof (RP 1 ltac:(lia)) as H1. unfold inr32 in *.
  unfold X.M32. change (0 + 1) with 1.
  assert (E : (Znth 0 P 0 + 4294967296 * Znth 1 P 0) / 2 ^ 32 = Znth 1 P 0).
  { symmetry. apply Z.div_unique with (r := Znth 0 P 0); [lia | change (2 ^ 32) with 4294967296; lia]. }
  rewrite E. apply Z.mod_small. lia.
Qed.

Lemma srli_sb_2 : X86Lib.x86_store_bytes_u (X86Lib.x86_mm_srli_epi64 P 32) 2 = sublist 4 6 (X86Lib.x86_store_bytes_u P 8).
Proof.
  apply (X.list_ext_Z _ _ 2).
  - apply X86Lib.Zlength_x86_store_bytes_u. lia.
  - rewrite Zlength_sublist by (rewrite X86Lib.Zlength_x86_store_bytes_u; lia). lia.
  - intros j Hj. rewrite sb_lane by lia.
    rewrite Znth_sublist by (try rewrite X86Lib.Zlength_x86_store_bytes_u; lia).
    rewrite sb_lane by lia.
    assert (Hc : j = 0 \/ j = 1) by lia.
    destruct Hc as [-> | ->].
    + change (0 / 4) with 0. change (0 mod 4) with 0. change (0 + 4) with 4. change (4 / 4) with 1. change (4 mod 4) with 0.
      rewrite srli64_32_0. reflexivity.
    + change (1 / 4) with 0. change (1 mod 4) with 1. change (1 + 4) with 5. change (5 / 4) with 1. change (5 mod 4) with 1.
      rewrite srli64_32_0. reflexivity.
Qed.

Lemma extract0 : X86Lib.x86_mm_extract_epi8 P 0 = Znth 0 (X86Lib.x86_store_bytes_u P 8) 0.
Proof. rewrite sb_lane by lia. reflexivity. Qed.

Lemma extract_srli32_16 : X86Lib.x86_mm_extract_epi8 (X86Lib.x86_mm_srli_epi32 P 16) 0 = Znth 2 (X86Lib.x86_store_bytes_u P 8) 0.
Proof.
  rewrite sb_lane by lia. unfold X86Lib.x86_mm_extract_epi8, X86Lib.x86_mm_srli_epi32, X.lw1.
  change (0 mod 16 / 4) with 0. rewrite X.Znth_agen by lia. unfold X.l_srli_epi32, X.byte. change (16 <? 32) with true. cbv iota.
  change (0 mod 4) with 0. change (2 / 4) with 0. change (2 mod 4) with 2.
  change (256 ^ 0) with 1. change (256 ^ 2) with 65536. rewrite !Z.div_1_r. change (2 ^ 16) with 65536. reflexivity.
Qed.

Lemma extract_srli64 : X86Lib.x86_mm_extract_epi8 (X86Lib.x86_mm_srli_epi64 P 32) 0 = Znth 4 (X86Lib.x86_store_bytes_u P 8) 0.
Proof.
  rewrite sb_lane by lia. unfold X86Lib.x86_mm_extract_epi8.
  change (0 mod 16 / 4) with 0. change (0 mod 4) with 0. change (4 / 4) with 1. change (4 mod 4) with 0.
  rewrite srli64_32_0. reflexivity.
Qed.

Lemma extract_srli64_srli32 : X86Lib.x86_mm_extract_epi8 (X86Lib.x86_mm_srli_epi32 (X86Lib.x86_mm_srli_epi64 P 32) 16) 0
  = Znth 6 (X86Lib.x86_store_bytes_u P 8) 0.
Proof.
  rewrite sb_lane by lia. unfold X86Lib.x86_mm_extract_epi8, X86Lib.x86_mm_srli_epi32, X.lw1.
  change (0 mod 16 / 4) with 0. rewrite X.Znth_agen by lia. unfold X.l_srli_epi32, X.byte. change (16 <? 32) with true. cbv iota.
  change (0 mod 4) with 0. change (6 / 4) with 1. change (6 mod 4) with 2.
  rewrite srli64_32_0.
  change (256 ^ 0) with 1. change (256 ^ 2) with 65536. rewrite !Z.div_1_r. change (2 ^ 16) with 65536. reflexivity.
Qed.
End tail_pieces.

(* ------------------------------------------------------------------ pieces as sublists of the 8-byte result *)
Lemma byte_range : forall w k, 0 <= X.byte w k < 256.
Proof. intros. unfold X.byte. apply Z.mod_pos_bound. lia. Qed.

Lemma ex8_sb : forall P k n, 0 <= n -> 0 <= k < n -> unsigned_last_nbits (Znth k (X86Lib.x86_store_bytes_u P n) 0) 8 = Znth k (X86Lib.x86_store_bytes_u P n) 0.
Proof.
  intros P k n Hn Hk. rewrite sb_lane by lia. unfold unsigned_last_nbits.
  change (2 ^ 8) with 256. apply Z.mod_small. apply byte_range.
Qed.

Section tail_pieces2.
Variable P : list Z.
Hypothesis LP : Zlength P = 4.
Hypothesis RP : forall j, 0 <= j < 4 -> inr32 (Znth j P 0).
Let P8 := X86Lib.x86_store_bytes_u P 8.

Lemma ex_single : forall k x, 0 <= k < 8 -> x = Znth k P8 0 -> [unsigned_last_nbits x 8] = sublist k (k + 1) P8.
Proof.
  intros k x Hk ->. rewrite (sublist_single 0 k P8) by (unfold P8; rewrite X86Lib.Zlength_x86_store_bytes_u; lia).
  unfold P8. rewrite ex8_sb by lia. reflexivity.
Qed.

Lemma piece_ex0 : [unsigned_last_nbits (X86Lib.x86_mm_extract_epi8 P 0) 8] = sublist 0 1 P8.
Proof. replace 1 with (0 + 1) by lia. apply ex_single; [lia | apply extract0; auto]. Qed.
Lemma piece_ex2 : [unsigned_last_nbits (X86Lib.x86_mm_extract_epi8 (X86Lib.x86_mm_srli_epi32 P 16) 0) 8] = sublist 2 3 P8.
Proof. replace 3 with (2 + 1) by lia. apply ex_single; [lia | apply extract_srli32_16; auto]. Qed.
Lemma piece_ex4 : [unsigned_last_nbits (X86Lib.x86_mm_extract_epi8 (X86Lib.x86_mm_srli_epi64 P 32) 0) 8] = sublist 4 5 P8.
Proof. replace 5 with (4 + 1) by lia. apply ex_single; [lia | apply extract_srli64; auto]. Qed.
Lemma piece_ex6 : [unsigned_last_nbits (X86Lib.x86_mm_extract_epi8 (X86Lib.x86_mm_srli_epi32 (X86Lib.x86_mm_srli_epi64 P 32) 16) 0) 8] = sublist 6 7 P8.
Proof. replace 7 with (6 + 1) by lia. apply ex_single; [lia | apply extract_srli64_srli32; auto]. Qed.
Lemma piece_sb : forall n, 0 <= n <= 8 -> X86Lib.x86_store_bytes_u P n = sublist 0 n P8.
Proof. intros. apply sb_prefix. lia. Qed.
Lemma piece_srli : X86Lib.x86_store_bytes_u (X86Lib.x86_mm_srli_epi64 P 32) 2 = sublist 4 6 P8.
Proof. apply srli_sb_2; auto. Qed.
End tail_pieces2.

(* adjacent sublists in memory *)
Lemma sub_merge : forall x (l : list Z) a b c, 0 <= a <= b -> b <= c <= Zlength l ->
  UCharArray.full x (b - a) (sublist a b l) ** UCharArray.full (x + (b - a)) (c - b) (sublist b c l) |-- UCharArray.full x (c - a) (sublist a c l).
Proof.
  intros x l a b c H1 H2.
  pose proof (uchar_merge x (b - a) (c - b) (sublist a b l) (sublist b c l) ltac:(lia) ltac:(lia)) as H.
  replace (b - a + (c - b)) with (c - a) in H by lia.
  rewrite <- (sublist_split a c b l) in H by lia. exact H.
Qed.

(* the broadcast of the magic bias: the kernels write it as the float 12582912.0f *)
Lemma set1_magic : X86Lib.x86_mm256_set1_ps (fp32_of_real (Rdefinitions.Q2R {| QArith_base.Qnum := 125829120; QArith_base.Qden := 10 |}))
  = X86Lib.x86_mm256_set1_epi32 1262485504.
Proof.
  unfold X86Lib.x86_mm256_set1_ps, X86Lib.x86_mm256_set1_epi32.
  assert (E : X.bits32 (fp32_of_real (Rdefinitions.Q2R {| QArith_base.Qnum := 125829120; QArith_base.Qden := 10 |})) = X.u32 1262485504).
  { unfold X.bits32. rewrite magic_bits32. reflexivity. }
  rewrite E. reflexivity.
Qed.

Lemma sub_merge2 : forall x (l : list Z) a b c n m, n = b - a -> m = c - b -> 0 <= a <= b -> b <= c <= Zlength l ->
  UCharArray.full x n (sublist a b l) ** UCharArray.full (x + n) m (sublist b c l) |-- UCharArray.full x (n + m) (sublist a c l).
Proof.
  intros x l a b c n m Hn Hm H1 H2. subst n m.
  pose proof (uchar_merge x (b - a) (c - b) (sublist a b l) (sublist b c l) ltac:(lia) ltac:(lia)) as H.
  rewrite <- (sublist_split a c b l) in H by lia. exact H.
Qed.

Lemma close_out : forall o0 o1 k n n' (L0 Ln : list Z) bp, o1 = o0 + k -> n' = n -> 0 <= k -> 0 <= n -> k + n = bp ->
  UCharArray.full o0 k L0 ** UCharArray.full o1 n' Ln |-- UCharArray.full o0 bp (L0 ++ Ln).
Proof.
  intros. subst o1 n' bp. apply uchar_merge; assumption.
Qed.

Lemma ufacts : forall p n l, UCharArray.full p n l |-- “ uint8_list l ” && “ Zlength l = n ”.
Proof. intros. apply _derivable1_andp_intros; [apply uchar_full_range | apply UCharArray.full_Zlength]. Qed.

Lemma sub_merge2r : forall x (l : list Z) a b c n m, n = b - a -> m = c - b -> 0 <= a <= b -> b <= c <= Zlength l ->
  UCharArray.full (x + n) m (sublist b c l) ** UCharArray.full x n (sublist a b l) |-- UCharArray.full x (n + m) (sublist a c l).
Proof.
  intros. rewrite (logic_equiv_sepcon_comm (UCharArray.full (x + n) m (sublist b c l))). apply sub_merge2; assumption.
Qed.

Lemma store_uchar_full : forall p v, store_uchar p v |-- UCharArray.full p 1 (v :: nil).
Proof.
  intros. unfold UCharArray.full, store_array. simpl.
  replace (p + 0) with p by lia. entailer!.
Qed.

Lemma poly_store_uchar_full : forall p v, p # UChar |-> v |-- UCharArray.full p 1 (v :: nil).
Proof.
  intros. unfold UCharArray.full, store_array. simpl.
  replace (p + 0) with p by lia. entailer!.
Qed.
