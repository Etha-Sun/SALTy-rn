Lemma proof_of_xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_1 : xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_1.
Proof.
  unfold xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_1; left; intros.
  prop_apply (ufacts input_a_pre (batch_pre + 16) A).
  prop_apply (ufacts input_b_pre (batch_pre + 16) B).
  Intros.
  repeat match goal with H : (uint8_list _ /\ _) |- _ => destruct H end.
  repeat rewrite sizeof_uchar in *.
  repeat rewrite Z.mul_1_r in *.
  try (match goal with H : ?r = X86Lib.x86_mm_extract_epi8 _ _ |- _ => subst r end).
  subst k.
  subst batch.
  match goal with
  | UA : uint8_list A, UB : uint8_list B, Hm : X86Lib.R_mm256_mul_ps _ _ ?R,
    Ha : X86Lib.R_mm256_add_ps (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps ?R _) _) _ ?Rb |- _ =>
      pose proof (x86_chunk_vprelu_load128 zpa zpb zpo pm nm mn mx A B (batch_pre - 7) 7 R Rb UA UB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hm Ha) as Hch;
      set (W := X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 (1262485504 - zpo))) in *
  end.
  rewrite x86_pack8_pk4 in Hch.
  first [ match goal with |- context [store_uchar (output + ?o) ?v] => sep_apply (store_uchar_full (output + o) v) end
        | match goal with |- context [store_uchar output ?v] => sep_apply (store_uchar_full output v) end
        | match goal with |- context [(output + ?o) # UChar |-> ?v] => sep_apply (poly_store_uchar_full (output + o) v) end
        | match goal with |- context [output # UChar |-> ?v] => sep_apply (poly_store_uchar_full output v) end ].
  pose proof (piece_sb (x86_pk4 W) 4 ltac:(lia)) as Hp_0.
  first [pose proof (piece_srli (x86_pk4 W) (pk4_lanes W)) as Hp_1 | pose proof (piece_srli (x86_pk4 W) (Zlength_pk4 W) (pk4_lanes W)) as Hp_1].
  first [pose proof (piece_ex6 (x86_pk4 W) (pk4_lanes W)) as Hp_2 | pose proof (piece_ex6 (x86_pk4 W) (Zlength_pk4 W) (pk4_lanes W)) as Hp_2].
  unfold x86_pk4 in Hch, Hp_0, Hp_1, Hp_2.
  rewrite Hp_0, Hp_1, Hp_2.
  match type of Hch with sublist 0 _ ?l = _ => set (P8 := l) in * end.
  assert (HL8 : Zlength P8 = 8) by (unfold P8; apply X86Lib.Zlength_x86_store_bytes_u; lia).
  sep_apply (sub_merge2r output P8 0 4 6 4 2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  sep_apply (sub_merge2r output P8 0 6 7 (4 + 2) 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite Hch.
  sep_apply (close_out output_pre output (batch_pre - 7) 7 (4 + 2 + 1)
     (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 (batch_pre - 7) A) (sublist 0 (batch_pre - 7) B))
     (prelu_list zpa zpb zpo pm nm mn mx (sublist (batch_pre - 7) (batch_pre - 7 + 7) A) (sublist (batch_pre - 7) (batch_pre - 7 + 7) B))
     batch_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  pose proof (prelu_list_sublist_split zpa zpb zpo pm nm mn mx A B (batch_pre - 7) 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E0.
  replace (batch_pre - 7 + 7) with batch_pre in E0 by lia.
  rewrite E0.
  replace (batch_pre - 7 + 7) with batch_pre by lia.
  entailer!.
Qed.

Lemma proof_of_xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_2 : xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_2.
Proof.
  unfold xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_2; left; intros.
  prop_apply (ufacts input_a_pre (batch_pre + 16) A).
  prop_apply (ufacts input_b_pre (batch_pre + 16) B).
  Intros.
  repeat match goal with H : (uint8_list _ /\ _) |- _ => destruct H end.
  repeat rewrite sizeof_uchar in *.
  repeat rewrite Z.mul_1_r in *.
  try (match goal with H : ?r = X86Lib.x86_mm_extract_epi8 _ _ |- _ => subst r end).
  subst k.
  subst batch.
  match goal with
  | UA : uint8_list A, UB : uint8_list B, Hm : X86Lib.R_mm256_mul_ps _ _ ?R,
    Ha : X86Lib.R_mm256_add_ps (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps ?R _) _) _ ?Rb |- _ =>
      pose proof (x86_chunk_vprelu_load128 zpa zpb zpo pm nm mn mx A B (batch_pre - 3) 3 R Rb UA UB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hm Ha) as Hch;
      set (W := X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 (1262485504 - zpo))) in *
  end.
  rewrite x86_pack8_pk4 in Hch.
  pose proof (piece_sb (x86_pk4 W) 2 ltac:(lia)) as Hp_0.
  pose proof (piece_ex2 (x86_pk4 W)) as Hp_1.
  unfold x86_pk4 in Hch, Hp_0, Hp_1.
  rewrite Hp_0, Hp_1.
  match type of Hch with sublist 0 _ ?l = _ => set (P8 := l) in * end.
  assert (HL8 : Zlength P8 = 8) by (unfold P8; apply X86Lib.Zlength_x86_store_bytes_u; lia).
  rewrite <- (sublist_split 0 3 2 P8) by lia.
  rewrite Hch.
  sep_apply (close_out output_pre output (batch_pre - 3) 3 (2 + 1)
     (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 (batch_pre - 3) A) (sublist 0 (batch_pre - 3) B))
     (prelu_list zpa zpb zpo pm nm mn mx (sublist (batch_pre - 3) (batch_pre - 3 + 3) A) (sublist (batch_pre - 3) (batch_pre - 3 + 3) B))
     batch_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  pose proof (prelu_list_sublist_split zpa zpb zpo pm nm mn mx A B (batch_pre - 3) 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E0.
  replace (batch_pre - 3 + 3) with batch_pre in E0 by lia.
  rewrite E0.
  replace (batch_pre - 3 + 3) with batch_pre by lia.
  entailer!.
Qed.

Lemma proof_of_xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_3 : xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_3.
Proof.
  unfold xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_3; left; intros.
  prop_apply (ufacts input_a_pre (batch_pre + 16) A).
  prop_apply (ufacts input_b_pre (batch_pre + 16) B).
  Intros.
  repeat match goal with H : (uint8_list _ /\ _) |- _ => destruct H end.
  repeat rewrite sizeof_uchar in *.
  repeat rewrite Z.mul_1_r in *.
  try (match goal with H : ?r = X86Lib.x86_mm_extract_epi8 _ _ |- _ => subst r end).
  subst k.
  subst batch.
  match goal with
  | UA : uint8_list A, UB : uint8_list B, Hm : X86Lib.R_mm256_mul_ps _ _ ?R,
    Ha : X86Lib.R_mm256_add_ps (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps ?R _) _) _ ?Rb |- _ =>
      pose proof (x86_chunk_vprelu_load128 zpa zpb zpo pm nm mn mx A B (batch_pre - 5) 5 R Rb UA UB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hm Ha) as Hch;
      set (W := X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 (1262485504 - zpo))) in *
  end.
  rewrite x86_pack8_pk4 in Hch.
  pose proof (piece_sb (x86_pk4 W) 4 ltac:(lia)) as Hp_0.
  first [pose proof (piece_ex4 (x86_pk4 W) (pk4_lanes W)) as Hp_1 | pose proof (piece_ex4 (x86_pk4 W) (Zlength_pk4 W) (pk4_lanes W)) as Hp_1].
  unfold x86_pk4 in Hch, Hp_0, Hp_1.
  rewrite Hp_0, Hp_1.
  match type of Hch with sublist 0 _ ?l = _ => set (P8 := l) in * end.
  assert (HL8 : Zlength P8 = 8) by (unfold P8; apply X86Lib.Zlength_x86_store_bytes_u; lia).
  rewrite <- (sublist_split 0 5 4 P8) by lia.
  rewrite Hch.
  sep_apply (close_out output_pre output (batch_pre - 5) 5 (4 + 1)
     (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 (batch_pre - 5) A) (sublist 0 (batch_pre - 5) B))
     (prelu_list zpa zpb zpo pm nm mn mx (sublist (batch_pre - 5) (batch_pre - 5 + 5) A) (sublist (batch_pre - 5) (batch_pre - 5 + 5) B))
     batch_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  pose proof (prelu_list_sublist_split zpa zpb zpo pm nm mn mx A B (batch_pre - 5) 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E0.
  replace (batch_pre - 5 + 5) with batch_pre in E0 by lia.
  rewrite E0.
  replace (batch_pre - 5 + 5) with batch_pre by lia.
  entailer!.
Qed.

Lemma proof_of_xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_4 : xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_4.
Proof.
  unfold xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_4; left; intros.
  prop_apply (ufacts input_a_pre (batch_pre + 16) A).
  prop_apply (ufacts input_b_pre (batch_pre + 16) B).
  Intros.
  repeat match goal with H : (uint8_list _ /\ _) |- _ => destruct H end.
  repeat rewrite sizeof_uchar in *.
  repeat rewrite Z.mul_1_r in *.
  try (match goal with H : ?r = X86Lib.x86_mm_extract_epi8 _ _ |- _ => subst r end).
  subst k.
  subst batch.
  match goal with
  | UA : uint8_list A, UB : uint8_list B, Hm : X86Lib.R_mm256_mul_ps _ _ ?R,
    Ha : X86Lib.R_mm256_add_ps (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps ?R _) _) _ ?Rb |- _ =>
      pose proof (x86_chunk_vprelu_load128 zpa zpb zpo pm nm mn mx A B (batch_pre - 1) 1 R Rb UA UB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hm Ha) as Hch;
      set (W := X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 (1262485504 - zpo))) in *
  end.
  rewrite x86_pack8_pk4 in Hch.
  first [ match goal with |- context [store_uchar (output + ?o) ?v] => sep_apply (store_uchar_full (output + o) v) end
        | match goal with |- context [store_uchar output ?v] => sep_apply (store_uchar_full output v) end
        | match goal with |- context [(output + ?o) # UChar |-> ?v] => sep_apply (poly_store_uchar_full (output + o) v) end
        | match goal with |- context [output # UChar |-> ?v] => sep_apply (poly_store_uchar_full output v) end ].
  pose proof (piece_ex0 (x86_pk4 W)) as Hp_0.
  unfold x86_pk4 in Hch, Hp_0.
  rewrite Hp_0.
  match type of Hch with sublist 0 _ ?l = _ => set (P8 := l) in * end.
  assert (HL8 : Zlength P8 = 8) by (unfold P8; apply X86Lib.Zlength_x86_store_bytes_u; lia).
  rewrite Hch.
  sep_apply (close_out output_pre output (batch_pre - 1) 1 1
     (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 (batch_pre - 1) A) (sublist 0 (batch_pre - 1) B))
     (prelu_list zpa zpb zpo pm nm mn mx (sublist (batch_pre - 1) (batch_pre - 1 + 1) A) (sublist (batch_pre - 1) (batch_pre - 1 + 1) B))
     batch_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  pose proof (prelu_list_sublist_split zpa zpb zpo pm nm mn mx A B (batch_pre - 1) 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E0.
  replace (batch_pre - 1 + 1) with batch_pre in E0 by lia.
  rewrite E0.
  replace (batch_pre - 1 + 1) with batch_pre by lia.
  entailer!.
Qed.

Lemma proof_of_xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_5 : xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_5.
Proof.
  unfold xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_5; left; intros.
  prop_apply (ufacts input_a_pre (batch_pre + 16) A).
  prop_apply (ufacts input_b_pre (batch_pre + 16) B).
  Intros.
  repeat match goal with H : (uint8_list _ /\ _) |- _ => destruct H end.
  repeat rewrite sizeof_uchar in *.
  repeat rewrite Z.mul_1_r in *.
  try (match goal with H : ?r = X86Lib.x86_mm_extract_epi8 _ _ |- _ => subst r end).
  subst k.
  subst batch.
  match goal with
  | UA : uint8_list A, UB : uint8_list B, Hm : X86Lib.R_mm256_mul_ps _ _ ?R,
    Ha : X86Lib.R_mm256_add_ps (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps ?R _) _) _ ?Rb |- _ =>
      pose proof (x86_chunk_vprelu_load128 zpa zpb zpo pm nm mn mx A B (batch_pre - 6) 6 R Rb UA UB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hm Ha) as Hch;
      set (W := X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 (1262485504 - zpo))) in *
  end.
  rewrite x86_pack8_pk4 in Hch.
  pose proof (piece_sb (x86_pk4 W) 4 ltac:(lia)) as Hp_0.
  first [pose proof (piece_srli (x86_pk4 W) (pk4_lanes W)) as Hp_1 | pose proof (piece_srli (x86_pk4 W) (Zlength_pk4 W) (pk4_lanes W)) as Hp_1].
  unfold x86_pk4 in Hch, Hp_0, Hp_1.
  rewrite Hp_0, Hp_1.
  match type of Hch with sublist 0 _ ?l = _ => set (P8 := l) in * end.
  assert (HL8 : Zlength P8 = 8) by (unfold P8; apply X86Lib.Zlength_x86_store_bytes_u; lia).
  sep_apply (sub_merge2r output P8 0 4 6 4 2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite Hch.
  sep_apply (close_out output_pre output (batch_pre - 6) 6 (4 + 2)
     (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 (batch_pre - 6) A) (sublist 0 (batch_pre - 6) B))
     (prelu_list zpa zpb zpo pm nm mn mx (sublist (batch_pre - 6) (batch_pre - 6 + 6) A) (sublist (batch_pre - 6) (batch_pre - 6 + 6) B))
     batch_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  pose proof (prelu_list_sublist_split zpa zpb zpo pm nm mn mx A B (batch_pre - 6) 6 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E0.
  replace (batch_pre - 6 + 6) with batch_pre in E0 by lia.
  rewrite E0.
  replace (batch_pre - 6 + 6) with batch_pre by lia.
  entailer!.
Qed.

Lemma proof_of_xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_6 : xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_6.
Proof.
  unfold xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_6; left; intros.
  prop_apply (ufacts input_a_pre (batch_pre + 16) A).
  prop_apply (ufacts input_b_pre (batch_pre + 16) B).
  Intros.
  repeat match goal with H : (uint8_list _ /\ _) |- _ => destruct H end.
  repeat rewrite sizeof_uchar in *.
  repeat rewrite Z.mul_1_r in *.
  try (match goal with H : ?r = X86Lib.x86_mm_extract_epi8 _ _ |- _ => subst r end).
  subst k.
  subst batch.
  match goal with
  | UA : uint8_list A, UB : uint8_list B, Hm : X86Lib.R_mm256_mul_ps _ _ ?R,
    Ha : X86Lib.R_mm256_add_ps (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps ?R _) _) _ ?Rb |- _ =>
      pose proof (x86_chunk_vprelu_load128 zpa zpb zpo pm nm mn mx A B (batch_pre - 2) 2 R Rb UA UB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hm Ha) as Hch;
      set (W := X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 (1262485504 - zpo))) in *
  end.
  rewrite x86_pack8_pk4 in Hch.
  pose proof (piece_sb (x86_pk4 W) 2 ltac:(lia)) as Hp_0.
  unfold x86_pk4 in Hch, Hp_0.
  rewrite Hp_0.
  match type of Hch with sublist 0 _ ?l = _ => set (P8 := l) in * end.
  assert (HL8 : Zlength P8 = 8) by (unfold P8; apply X86Lib.Zlength_x86_store_bytes_u; lia).
  rewrite Hch.
  sep_apply (close_out output_pre output (batch_pre - 2) 2 2
     (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 (batch_pre - 2) A) (sublist 0 (batch_pre - 2) B))
     (prelu_list zpa zpb zpo pm nm mn mx (sublist (batch_pre - 2) (batch_pre - 2 + 2) A) (sublist (batch_pre - 2) (batch_pre - 2 + 2) B))
     batch_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  pose proof (prelu_list_sublist_split zpa zpb zpo pm nm mn mx A B (batch_pre - 2) 2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E0.
  replace (batch_pre - 2 + 2) with batch_pre in E0 by lia.
  rewrite E0.
  replace (batch_pre - 2 + 2) with batch_pre by lia.
  entailer!.
Qed.

Lemma proof_of_xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_7 : xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_7.
Proof.
  unfold xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_7; left; intros.
  prop_apply (ufacts input_a_pre (batch_pre + 16) A).
  prop_apply (ufacts input_b_pre (batch_pre + 16) B).
  Intros.
  repeat match goal with H : (uint8_list _ /\ _) |- _ => destruct H end.
  repeat rewrite sizeof_uchar in *.
  repeat rewrite Z.mul_1_r in *.
  try (match goal with H : ?r = X86Lib.x86_mm_extract_epi8 _ _ |- _ => subst r end).
  subst k.
  subst batch.
  match goal with
  | UA : uint8_list A, UB : uint8_list B, Hm : X86Lib.R_mm256_mul_ps _ _ ?R,
    Ha : X86Lib.R_mm256_add_ps (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps ?R _) _) _ ?Rb |- _ =>
      pose proof (x86_chunk_vprelu_load128 zpa zpb zpo pm nm mn mx A B (batch_pre - 4) 4 R Rb UA UB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hm Ha) as Hch;
      set (W := X86Lib.x86_mm256_sub_epi32 (X86Lib.x86_mm256_castps_si256 Rb) (X86Lib.x86_mm256_set1_epi32 (1262485504 - zpo))) in *
  end.
  rewrite x86_pack8_pk4 in Hch.
  pose proof (piece_sb (x86_pk4 W) 4 ltac:(lia)) as Hp_0.
  unfold x86_pk4 in Hch, Hp_0.
  rewrite Hp_0.
  match type of Hch with sublist 0 _ ?l = _ => set (P8 := l) in * end.
  assert (HL8 : Zlength P8 = 8) by (unfold P8; apply X86Lib.Zlength_x86_store_bytes_u; lia).
  rewrite Hch.
  sep_apply (close_out output_pre output (batch_pre - 4) 4 4
     (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 (batch_pre - 4) A) (sublist 0 (batch_pre - 4) B))
     (prelu_list zpa zpb zpo pm nm mn mx (sublist (batch_pre - 4) (batch_pre - 4 + 4) A) (sublist (batch_pre - 4) (batch_pre - 4 + 4) B))
     batch_pre ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  pose proof (prelu_list_sublist_split zpa zpb zpo pm nm mn mx A B (batch_pre - 4) 4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E0.
  replace (batch_pre - 4 + 4) with batch_pre in E0 by lia.
  rewrite E0.
  replace (batch_pre - 4 + 4) with batch_pre by lia.
  entailer!.
Qed.

Lemma proof_of_xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_1 : xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_1.
Proof.
  unfold xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_1; left; intros.
  prop_apply (uchar_full_range input_a_pre (batch_pre + 16) A).
  prop_apply (uchar_full_range input_b_pre (batch_pre + 16) B).
  Intros.
  Exists 0.
  entailer!.
  rewrite set1_magic.
  assert (E0 : prelu_list zpa zpb zpo pm nm mn mx (sublist 0 0 A) (sublist 0 0 B) = nil) by reflexivity.
  rewrite E0, UCharArray.full_empty.
  entailer!.
Qed.

Lemma proof_of_xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_2 : xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_2.
Proof.
  unfold xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_2; left; intros.
  prop_apply (uchar_full_range input_a_pre (batch_pre + 16) A).
  prop_apply (uchar_full_range input_b_pre (batch_pre + 16) B).
  Intros.
  rewrite sizeof_uchar, Z.mul_1_r in *.
  match goal with
  | UA : uint8_list A, UB : uint8_list B, Hm : X86Lib.R_mm256_mul_ps _ _ ?R,
    Ha : X86Lib.R_mm256_add_ps (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps ?R _) _) _ ?Rb |- _ =>
      pose proof (x86_chunk_vprelu_load zpa zpb zpo pm nm mn mx A B (batch_pre - batch) 8 R Rb UA UB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hm Ha) as Hch1; clear Hm Ha
  end.
  match goal with
  | UA : uint8_list A, UB : uint8_list B, Hm : X86Lib.R_mm256_mul_ps _ _ ?R,
    Ha : X86Lib.R_mm256_add_ps (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps ?R _) _) _ ?Rb |- _ =>
      pose proof (x86_chunk_vprelu_load zpa zpb zpo pm nm mn mx A B (batch_pre - batch + 8) 8 R Rb UA UB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hm Ha) as Hch2; clear Hm Ha
  end.
  rewrite sublist_self in Hch1 by (rewrite Zlength_xv_pack; lia).
  rewrite sublist_self in Hch2 by (rewrite Zlength_xv_pack; lia).
  rewrite x86_pack8_pk4 in Hch1, Hch2. unfold x86_pk4 in Hch1, Hch2.
  rewrite Hch1, Hch2.
  Exists (k_2 + 16).
  entailer!.
  assert (Hk : batch_pre - batch = k_2) by lia.
  rewrite Hk.
  rewrite !Z.mul_1_r.
  replace (output + (8 + 8)) with (output + 16) by lia.
  replace (batch - 8 - 8) with (batch - 16) by lia.
  rewrite (prelu_list_sublist_split zpa zpb zpo pm nm mn mx A B k_2 16) by lia.
  rewrite (prelu_cat zpa zpb zpo pm nm mn mx A B k_2 (k_2 + 8) (k_2 + 16)) by lia.
  replace (k_2 + 8 + 8) with (k_2 + 16) by lia.
  sep_apply (uchar_merge output 8 8
     (prelu_list zpa zpb zpo pm nm mn mx (sublist k_2 (k_2 + 8) A) (sublist k_2 (k_2 + 8) B))
     (prelu_list zpa zpb zpo pm nm mn mx (sublist (k_2 + 8) (k_2 + 16) A) (sublist (k_2 + 8) (k_2 + 16) B)) ltac:(lia) ltac:(lia)).
  assert (Hout : output = output_pre + k_2) by lia.
  rewrite Hout.
  sep_apply (uchar_merge output_pre k_2 (8 + 8)
     (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 k_2 A) (sublist 0 k_2 B))
     (prelu_list zpa zpb zpo pm nm mn mx (sublist k_2 (k_2 + 8) A) (sublist k_2 (k_2 + 8) B) ++
      prelu_list zpa zpb zpo pm nm mn mx (sublist (k_2 + 8) (k_2 + 16) A) (sublist (k_2 + 8) (k_2 + 16) B)) ltac:(lia) ltac:(lia)).
  replace (k_2 + (8 + 8)) with (k_2 + 16) by lia.
  entailer!.
Qed.

Lemma proof_of_xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_3 : xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_3.
Proof.
  unfold xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_3; left; intros.
  Exists k.
  entailer!.
  apply Z.rem_1_r.
Qed.

Lemma proof_of_xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_4 : xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_4.
Proof.
  unfold xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_4; left; intros.
  prop_apply (uchar_full_range input_a_pre (batch_pre + 16) A).
  prop_apply (uchar_full_range input_b_pre (batch_pre + 16) B).
  Intros.
  rewrite sizeof_uchar, Z.mul_1_r in *.
  match goal with
  | UA : uint8_list A, UB : uint8_list B, Hm : X86Lib.R_mm256_mul_ps _ _ ?R,
    Ha : X86Lib.R_mm256_add_ps (X86Lib.x86_mm256_min_ps (X86Lib.x86_mm256_max_ps ?R _) _) _ ?Rb |- _ =>
      pose proof (x86_chunk_vprelu_load zpa zpb zpo pm nm mn mx A B (batch_pre - batch_2) 8 R Rb UA UB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hm Ha) as Hch
  end.
  rewrite sublist_self in Hch by (rewrite Zlength_xv_pack; lia).
  rewrite x86_pack8_pk4 in Hch.
  unfold x86_pk4 in Hch.
  rewrite Hch.
  Exists (k_3 + 8).
  entailer!.
  replace (batch_pre - batch_2) with k_3 by lia.
  rewrite (prelu_list_sublist_split zpa zpb zpo pm nm mn mx A B k_3 8) by lia.
  assert (Hout : output_2 = output_pre + k_3) by lia.
  rewrite Hout.
  sep_apply (uchar_merge output_pre k_3 8 (prelu_list zpa zpb zpo pm nm mn mx (sublist 0 k_3 A) (sublist 0 k_3 B))
               (prelu_list zpa zpb zpo pm nm mn mx (sublist k_3 (k_3 + 8) A) (sublist k_3 (k_3 + 8) B)) ltac:(lia) ltac:(lia)).
  entailer!.
Qed.

Lemma proof_of_xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_5 : xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_5.
Proof.
  unfold xnn_qu8_vprelu_ukernel__avx2_u16_entail_wit_5; intros.
  try rewrite sizeof_uchar in *.
  assert (Hc : batch = 1 \/ batch = 2 \/ batch = 3 \/ batch = 4 \/ batch = 5 \/ batch = 6 \/ batch = 7) by lia.
  destruct Hc as [Hc | [Hc | [Hc | [Hc | [Hc | [Hc | Hc]]]]]].
  all: avx_pick k_3 Hc.
Qed.

Lemma proof_of_xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_8 : xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_8.
Proof.
  unfold xnn_qu8_vprelu_ukernel__avx2_u16_return_wit_8; left; intros.
  assert (Hk : k_2 = batch_pre) by lia.
  rewrite Hk.
  entailer!.
Qed.
