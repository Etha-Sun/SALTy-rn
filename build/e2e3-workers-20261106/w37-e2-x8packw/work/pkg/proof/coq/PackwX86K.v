(* Lemmas about the AVX2 registers of impl/x8-packw-x8c8-gemm-goi-avx2.c: the bias header copy (loadu of 8 words, storeu of 32 bytes),
   the zero header and the 64-bit slots of the KC loops.  Everything is stated about the library functions of X86Lib.v. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From X86Lib Require Import X86Base X86Lib.
From VektoRvv Require Import RvvModel.
From PackwRef Require Import PackwRef PackwK PackwLemmas.
Local Open Scope Z_scope.

Lemma word_byte_byte : forall w t, 0 <= t -> word_byte w t = byte w t.
Proof.
  intros w t Ht. unfold word_byte, byte.
  replace (2 ^ (8 * t)) with (256 ^ t); [ reflexivity | ].
  rewrite Z.pow_mul_r by lia. reflexivity.
Qed.

(* bias header: loadu of the 8 words at [off], storeu of 32 bytes *)
Lemma x86_bias_store : forall (W : list Z) off,
  0 <= off -> off + 8 <= Zlength W ->
  x86_store_bytes_u (x86_mm256_loadu_si256_u32 W off) 32 = bytes_of_words (sublist off (off + 8) W).
Proof.
  intros W off Ho Hon.
  apply (proj2 (list_eq_ext _ _ 0)).
  assert (HL2 : Zlength (bytes_of_words (sublist off (off + 8) W)) = 32).
  { rewrite Zlength_bytes_of_words, Zlength_sublist by lia. lia. }
  unfold x86_store_bytes_u.
  rewrite Zlength_agen by lia. rewrite HL2. split; [ reflexivity | ].
  intros j Hj.
  rewrite Znth_agen by lia.
  rewrite bw_nth_j by (rewrite Zlength_sublist by lia; lia).
  assert (Hq : 0 <= j / 4 < 8) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
  rewrite Znth_sublist by lia.
  unfold x86_mm256_loadu_si256_u32. rewrite Znth_agen by lia.
  rewrite word_byte_byte by (apply Z.mod_pos_bound; lia).
  replace (j / 4 + off) with (off + j / 4) by lia.
  reflexivity.
Qed.

Lemma x86_zero_store : x86_store_bytes_u x86_mm256_setzero_si256 32 = zeros 32.
Proof.
  unfold x86_store_bytes_u, x86_mm256_setzero_si256.
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite Zlength_agen by lia. rewrite Zlength_zeros by lia. split; [ reflexivity | ].
  intros j Hj. rewrite Znth_agen by lia. rewrite Znth_zeros by lia.
  assert (Hq : 0 <= j / 4 < 8) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
  rewrite Znth_agen by lia. unfold byte. rewrite Zdiv_0_l. reflexivity.
Qed.

From PackwRef Require Import PackwX86Net.

(* ---- the 32-byte KC step: 8 loads of 32 bytes, the unpack/permute network, 8 stores of 32 bytes ---- *)
Lemma x86_store_bytes_app : forall (A B : list Z) n, Zlength A = 8 -> 0 <= n ->
  x86_store_bytes_u (A ++ B) (32 + n) = x86_store_bytes_u A 32 ++ x86_store_bytes_u B n.
Proof.
  intros A B n HA Hn.
  unfold x86_store_bytes_u.
  set (g1 := fun k0 : Z => byte (Znth (k0 / 4) A 0) (k0 mod 4)).
  set (g2 := fun k0 : Z => byte (Znth (k0 / 4) B 0) (k0 mod 4)).
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite Zlength_app, !Zlength_agen by lia. split; [ reflexivity | ].
  intros k Hk.
  rewrite Znth_agen by lia.
  assert (HL : Zlength (agen 32 g1) = 32) by (apply Zlength_agen; lia).
  assert (Hn4 : Zlength (agen n g2) = n) by (apply Zlength_agen; lia).
  destruct (Z_lt_dec k 32) as [Hl|Hl].
  - rewrite (app_Znth1 0 (agen 32 g1) (agen n g2) k) by lia.
    rewrite Znth_agen by lia.
    assert (Hq : 0 <= k / 4 < 8) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
    rewrite (app_Znth1 0 A B (k / 4)) by lia. reflexivity.
  - rewrite (app_Znth2 0 (agen 32 g1) (agen n g2) k) by lia.
    rewrite HL.
    rewrite Znth_agen by lia.
    assert (Hq : 8 <= k / 4) by (apply Z.div_le_lower_bound; lia).
    rewrite (app_Znth2 0 A B (k / 4)) by lia.
    assert (Hd : k / 4 - Zlength A = (k - 32) / 4).
    { rewrite HA. replace (k - 32) with (k + (-8) * 4) by lia. rewrite Z.div_add by lia. lia. }
    assert (Hm : (k - 32) mod 4 = k mod 4).
    { replace (k - 32) with (k + (-8) * 4) by lia. rewrite Z.mod_add by lia. reflexivity. }
    rewrite Hd. unfold g2. rewrite Hm. reflexivity.
Qed.

Definition k32_wf (X : list Z) (o0 o1 o2 o3 o4 o5 o6 o7 : Z) (r j : Z) : Z :=
  x86_word_b X (Znth r (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) 0 + 4 * j).

(* the eight vectors that the program stores, in store order, exactly as built in the program text *)
Definition k32_prog (X : list Z) (o0 o1 o2 o3 o4 o5 o6 o7 : Z) : list Z * (list Z * (list Z * (list Z * (list Z * (list Z * (list Z * list Z)))))) :=
  let v0 := x86_mm256_loadu_si256_b X o0 in let v1 := x86_mm256_loadu_si256_b X o1 in
  let v2 := x86_mm256_loadu_si256_b X o2 in let v3 := x86_mm256_loadu_si256_b X o3 in
  let v4 := x86_mm256_loadu_si256_b X o4 in let v5 := x86_mm256_loadu_si256_b X o5 in
  let v6 := x86_mm256_loadu_si256_b X o6 in let v7 := x86_mm256_loadu_si256_b X o7 in
  let v01_02 := x86_mm256_unpacklo_epi64 v0 v1 in let v01_13 := x86_mm256_unpackhi_epi64 v0 v1 in
  let v23_02 := x86_mm256_unpacklo_epi64 v2 v3 in let v23_13 := x86_mm256_unpackhi_epi64 v2 v3 in
  let v45_02 := x86_mm256_unpacklo_epi64 v4 v5 in let v45_13 := x86_mm256_unpackhi_epi64 v4 v5 in
  let v67_02 := x86_mm256_unpacklo_epi64 v6 v7 in let v67_13 := x86_mm256_unpackhi_epi64 v6 v7 in
  (x86_mm256_permute2f128_si256 v01_02 v23_02 32,
  (x86_mm256_permute2f128_si256 v45_02 v67_02 32,
  (x86_mm256_permute2f128_si256 v01_13 v23_13 32,
  (x86_mm256_permute2f128_si256 v45_13 v67_13 32,
  (x86_mm256_permute2f128_si256 v01_02 v23_02 49,
  (x86_mm256_permute2f128_si256 v45_02 v67_02 49,
  (x86_mm256_permute2f128_si256 v01_13 v23_13 49,
   x86_mm256_permute2f128_si256 v45_13 v67_13 49))))))).

Lemma k32_prog_net : forall X o0 o1 o2 o3 o4 o5 o6 o7,
  net32 (k32_wf X o0 o1 o2 o3 o4 o5 o6 o7) =
  match k32_prog X o0 o1 o2 o3 o4 o5 o6 o7 with
  | (a0, (a1, (a2, (a3, (a4, (a5, (a6, a7))))))) => a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ a6 ++ a7 end.
Proof. intros. reflexivity. Qed.

Lemma k32_net_bytes : forall X o0 o1 o2 o3 o4 o5 o6 o7,
  (forall i, 0 <= Znth i X 0 < 256) ->
  x86_store_bytes_u (net32 (k32_wf X o0 o1 o2 o3 o4 o5 o6 o7)) 256 =
  agen 256 (fun p => Znth (Znth ((p mod 64) / 8) (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) 0 + (8 * (p / 64) + p mod 8)) X 0).
Proof.
  intros X o0 o1 o2 o3 o4 o5 o6 o7 HX.
  set (offs := o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil).
  pose proof (net32_bytes_ext (k32_wf X o0 o1 o2 o3 o4 o5 o6 o7) (fun r b => Znth (Znth r offs 0 + b) X 0) (fun r b => HX _)) as H.
  assert (HW : forall r j, k32_wf X o0 o1 o2 o3 o4 o5 o6 o7 r j =
    pk4 (Znth (Znth r offs 0 + 4 * j) X 0) (Znth (Znth r offs 0 + (4 * j + 1)) X 0) (Znth (Znth r offs 0 + (4 * j + 2)) X 0) (Znth (Znth r offs 0 + (4 * j + 3)) X 0)).
  { intros r j. unfold k32_wf, x86_word_b.
    replace (Znth r offs 0 + (4 * j + 1)) with (Znth r offs 0 + 4 * j + 1) by lia.
    replace (Znth r offs 0 + (4 * j + 2)) with (Znth r offs 0 + 4 * j + 2) by lia.
    replace (Znth r offs 0 + (4 * j + 3)) with (Znth r offs 0 + 4 * j + 3) by lia.
    reflexivity. }
  specialize (H HW). exact H.
Qed.

From PackwRef Require Import PackwTile.

Lemma agen_zgen : forall n (f : Z -> Z), 0 <= n -> agen n f = zgen n f.
Proof.
  intros n f Hn.
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite Zlength_agen by lia. rewrite Zlength_zgen by lia. split; [ reflexivity | ].
  intros p Hp. rewrite Znth_agen by lia. rewrite Znth_zgen by lia. reflexivity.
Qed.

(* window of [vl] tiles (64 bytes each) of the packed K section starting at tile [d], pointwise *)
Lemma pack_k8_win : forall (X : list Z) kc d vl o0 o1 o2 o3 o4 o5 o6 o7,
  0 <= d -> 0 <= vl -> 8 * (d + vl) <= kc ->
  sublist (64 * d) (64 * (d + vl)) (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7) =
  zgen (64 * vl) (fun p => Znth (Znth ((p mod 64) / 8) (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) 0 + (8 * d + (8 * (p / 64) + p mod 8))) X 0).
Proof.
  intros X kc d vl o0 o1 o2 o3 o4 o5 o6 o7 Hd Hvl Hkc.
  assert (Hkb : d + vl <= kbc kc) by (unfold kbc; apply Z.div_le_lower_bound; lia).
  assert (HP : Zlength (pack_k8 kc X o0 o1 o2 o3 o4 o5 o6 o7) = 64 * kbc kc) by (apply Zlength_pack_k8; lia).
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite Zlength_sublist by lia. rewrite Zlength_zgen by lia. split; [ lia | ].
  intros p Hp.
  rewrite Znth_sublist by lia.
  rewrite Znth_zgen by lia.
  unfold pack_k8. rewrite Znth_zgen by lia. cbv beta zeta.
  assert (E1 : (p + 64 * d) / 64 = d + p / 64).
  { replace (p + 64 * d) with (p + d * 64) by lia. rewrite Z.div_add by lia. lia. }
  assert (E2 : (p + 64 * d) mod 64 = p mod 64).
  { replace (p + 64 * d) with (p + d * 64) by lia. rewrite Z.mod_add by lia. reflexivity. }
  assert (E3 : (p + 64 * d) mod 8 = p mod 8).
  { replace (p + 64 * d) with (p + (8 * d) * 8) by lia. rewrite Z.mod_add by lia. reflexivity. }
  rewrite E1, E2, E3.
  assert (Hr : (p mod 64) mod 8 = p mod 8).
  { rewrite <- (Z.mod_add (p mod 64) (8 * (p / 64)) 8) by lia.
    f_equal. pose proof (Z.div_mod p 64 ltac:(lia)). lia. }
  assert (Hlt : (d + p / 64) * 8 + p mod 8 <? kc = true).
  { apply Z.ltb_lt. assert (p / 64 < vl) by (apply Z.div_lt_upper_bound; lia). pose proof (Z.mod_pos_bound p 8 ltac:(lia)). lia. }
  rewrite Hlt.
  set (z := Znth (p mod 64 / 8) (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) 0).
  replace (z + (d + p / 64) * 8 + p mod 8) with (z + (8 * d + (8 * (p / 64) + p mod 8))) by lia.
  reflexivity.
Qed.

(* the lia of this environment needs the Euclid facts of a division by a literal *)
Lemma kbc8 : forall kc, 0 <= kc -> kc <= 8 * ((kc + 7) / 8) /\ 8 * ((kc + 7) / 8) <= kc + 7.
Proof.
  intros kc H. pose proof (Z.div_mod (kc + 7) 8 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (kc + 7) 8 ltac:(lia)) as B. lia.
Qed.

Lemma Zlength_perm : forall a b i, Zlength (x86_mm256_permute2f128_si256 a b i) = 8.
Proof. intros. unfold x86_mm256_permute2f128_si256. apply Zlength_agen. lia. Qed.

Lemma store_cat8 : forall V0 V1 V2 V3 V4 V5 V6 V7 : list Z,
  Zlength V0 = 8 -> Zlength V1 = 8 -> Zlength V2 = 8 -> Zlength V3 = 8 -> Zlength V4 = 8 -> Zlength V5 = 8 -> Zlength V6 = 8 -> Zlength V7 = 8 ->
  x86_store_bytes_u (V0 ++ V1 ++ V2 ++ V3 ++ V4 ++ V5 ++ V6 ++ V7) 256 =
  x86_store_bytes_u V0 32 ++ x86_store_bytes_u V1 32 ++ x86_store_bytes_u V2 32 ++ x86_store_bytes_u V3 32 ++
  x86_store_bytes_u V4 32 ++ x86_store_bytes_u V5 32 ++ x86_store_bytes_u V6 32 ++ x86_store_bytes_u V7 32.
Proof.
  intros V0 V1 V2 V3 V4 V5 V6 V7 H0 H1 H2 H3 H4 H5 H6 H7.
  replace 256 with (32 + 224) by lia. rewrite (x86_store_bytes_app V0 _ 224 H0) by lia.
  replace 224 with (32 + 192) by lia. rewrite (x86_store_bytes_app V1 _ 192 H1) by lia.
  replace 192 with (32 + 160) by lia. rewrite (x86_store_bytes_app V2 _ 160 H2) by lia.
  replace 160 with (32 + 128) by lia. rewrite (x86_store_bytes_app V3 _ 128 H3) by lia.
  replace 128 with (32 + 96) by lia. rewrite (x86_store_bytes_app V4 _ 96 H4) by lia.
  replace 96 with (32 + 64) by lia. rewrite (x86_store_bytes_app V5 _ 64 H5) by lia.
  replace 64 with (32 + 32) by lia. rewrite (x86_store_bytes_app V6 _ 32 H6) by lia.
  replace 32 with (32 + 0) by lia.
  assert (Hz : x86_store_bytes_u V7 (32 + 0) = x86_store_bytes_u V7 32) by (f_equal; lia).
  rewrite Hz. reflexivity.
Qed.

Lemma k32_vecs : forall X o0 o1 o2 o3 o4 o5 o6 o7 V0 V1 V2 V3 V4 V5 V6 V7,
  (forall i, 0 <= Znth i X 0 < 256) ->
  (V0, (V1, (V2, (V3, (V4, (V5, (V6, V7))))))) = k32_prog X o0 o1 o2 o3 o4 o5 o6 o7 ->
  x86_store_bytes_u V0 32 ++ x86_store_bytes_u V1 32 ++ x86_store_bytes_u V2 32 ++ x86_store_bytes_u V3 32 ++
  x86_store_bytes_u V4 32 ++ x86_store_bytes_u V5 32 ++ x86_store_bytes_u V6 32 ++ x86_store_bytes_u V7 32 =
  agen 256 (fun p => Znth (Znth ((p mod 64) / 8) (o0 :: o1 :: o2 :: o3 :: o4 :: o5 :: o6 :: o7 :: nil) 0 + (8 * (p / 64) + p mod 8)) X 0).
Proof.
  intros X o0 o1 o2 o3 o4 o5 o6 o7 V0 V1 V2 V3 V4 V5 V6 V7 HX H.
  pose proof (k32_net_bytes X o0 o1 o2 o3 o4 o5 o6 o7 HX) as N.
  rewrite k32_prog_net in N.
  rewrite <- H in N.
  cbv iota in N.
  unfold k32_prog in H. cbv zeta in H.
  injection H as E0 E1 E2 E3 E4 E5 E6 E7.
  rewrite store_cat8 in N.
  - exact N.
  - rewrite E0. apply Zlength_perm.
  - rewrite E1. apply Zlength_perm.
  - rewrite E2. apply Zlength_perm.
  - rewrite E3. apply Zlength_perm.
  - rewrite E4. apply Zlength_perm.
  - rewrite E5. apply Zlength_perm.
  - rewrite E6. apply Zlength_perm.
  - rewrite E7. apply Zlength_perm.
Qed.

Lemma znth8_add : forall a0 a1 a2 a3 a4 a5 a6 a7 d q : Z, 0 <= q < 8 ->
  Znth q ((a0 + d) :: (a1 + d) :: (a2 + d) :: (a3 + d) :: (a4 + d) :: (a5 + d) :: (a6 + d) :: (a7 + d) :: nil) 0 =
  Znth q (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: nil) 0 + d.
Proof.
  intros a0 a1 a2 a3 a4 a5 a6 a7 d q Hq.
  destruct (Z.eq_dec q 0) as [->|N0]; [ reflexivity | ].
  destruct (Z.eq_dec q 1) as [->|N1]; [ reflexivity | ].
  destruct (Z.eq_dec q 2) as [->|N2]; [ reflexivity | ].
  destruct (Z.eq_dec q 3) as [->|N3]; [ reflexivity | ].
  destruct (Z.eq_dec q 4) as [->|N4]; [ reflexivity | ].
  destruct (Z.eq_dec q 5) as [->|N5]; [ reflexivity | ].
  destruct (Z.eq_dec q 6) as [->|N6]; [ reflexivity | ].
  assert (q = 7) by lia. subst q. reflexivity.
Qed.

(* the eight stored 32-byte slots of one K32 step are the window of the packed K section *)
Lemma k32_slice_eq : forall (X : list Z) kc d O0 O1 O2 O3 O4 O5 O6 O7 V0 V1 V2 V3 V4 V5 V6 V7,
  (forall i, 0 <= Znth i X 0 < 256) -> 0 <= d -> d mod 8 = 0 -> d + 32 <= kc ->
  (V0, (V1, (V2, (V3, (V4, (V5, (V6, V7))))))) = k32_prog X (O0 + d) (O1 + d) (O2 + d) (O3 + d) (O4 + d) (O5 + d) (O6 + d) (O7 + d) ->
  x86_store_bytes_u V0 32 ++ x86_store_bytes_u V1 32 ++ x86_store_bytes_u V2 32 ++ x86_store_bytes_u V3 32 ++
  x86_store_bytes_u V4 32 ++ x86_store_bytes_u V5 32 ++ x86_store_bytes_u V6 32 ++ x86_store_bytes_u V7 32 =
  sublist (8 * d) (8 * d + 256) (pack_k8 kc X O0 O1 O2 O3 O4 O5 O6 O7).
Proof.
  intros X kc d O0 O1 O2 O3 O4 O5 O6 O7 V0 V1 V2 V3 V4 V5 V6 V7 HX Hd Hm Hk H.
  rewrite (k32_vecs X _ _ _ _ _ _ _ _ V0 V1 V2 V3 V4 V5 V6 V7 HX H).
  pose proof (Z.div_mod d 8 ltac:(lia)) as DM.
  assert (Hdd : 8 * d = 64 * (d / 8)) by lia.
  assert (Hw := pack_k8_win X kc (d / 8) 4 O0 O1 O2 O3 O4 O5 O6 O7 ltac:(lia) ltac:(lia) ltac:(lia)).
  replace (64 * (d / 8 + 4)) with (8 * d + 256) in Hw by lia.
  rewrite <- Hdd in Hw. rewrite Hw.
  rewrite agen_zgen by lia.
  replace (64 * 4) with 256 by lia.
  assert (Hq : forall p, 0 <= p < 256 -> True) by (intros; exact I).
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite !Zlength_zgen by lia. split; [ reflexivity | ].
  intros p Hp. rewrite !Znth_zgen by lia.
  set (offs := (O0 + d) :: (O1 + d) :: (O2 + d) :: (O3 + d) :: (O4 + d) :: (O5 + d) :: (O6 + d) :: (O7 + d) :: nil).
  set (z := Znth ((p mod 64) / 8) offs 0).
  assert (Hr : 0 <= (p mod 64) / 8 < 8).
  { assert (H64 := Z.mod_pos_bound p 64 ltac:(lia)). split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]. }
  assert (Hz : z = Znth ((p mod 64) / 8) (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0 + d).
  { unfold z, offs. apply znth8_add. exact Hr. }
  replace (z + (8 * (p / 64) + p mod 8)) with (Znth ((p mod 64) / 8) (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0 + (8 * (d / 8) + (8 * (p / 64) + p mod 8))) by lia.
  reflexivity.
Qed.

Lemma bytes_znth : forall (X : list Z), Forall (fun v => 0 <= v < 256) X -> forall i, 0 <= Znth i X 0 < 256.
Proof.
  intros X HF i. unfold Znth.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length X)) as [Hl|Hg].
  - rewrite Forall_forall in HF. apply HF. apply nth_In. exact Hl.
  - rewrite (nth_overflow X 0 Hg). lia.
Qed.

Lemma mod32_mod8 : forall a, a mod 32 = 0 -> a mod 8 = 0.
Proof.
  intros a H. pose proof (Z.div_mod a 32 ltac:(lia)) as D.
  replace a with ((a / 32) * 4 * 8) by lia. apply Z.mod_mul. lia.
Qed.

Lemma Zlength_pfx : forall (X : list Z) kc n O0 O1 O2 O3 O4 O5 O6 O7, 0 <= kc -> 0 <= n -> n <= 64 * kbc kc ->
  Zlength (sublist 0 n (pack_k8 kc X O0 O1 O2 O3 O4 O5 O6 O7)) = n.
Proof.
  intros X kc n O0 O1 O2 O3 O4 O5 O6 O7 Hk Hn Hl.
  rewrite Zlength_sublist by (first [ lia | (rewrite Zlength_pack_k8 by lia; lia) ]). lia.
Qed.
