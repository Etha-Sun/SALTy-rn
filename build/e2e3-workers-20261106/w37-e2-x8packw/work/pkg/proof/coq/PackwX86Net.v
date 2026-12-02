(* The AVX2 KC main loop (multiple of 8x32) of impl/x8-packw-x8c8-gemm-goi-avx2.c: 8 rows of 32 bytes are transposed with
   unpacklo/unpackhi_epi64 and permute2f128 (0x20 / 0x31) and stored as eight 32-byte vectors at out+0, 32, ..., 224.
   Claim: out[64*kb + 8*r + j] = row_r[8*kb + j]   (kb < 4, r < 8, j < 8).
   Proof idea: the network only permutes 32-bit words; with the row words left abstract ([Wf r j]) the network is evaluated by
   computation (vm_compute on open terms) and the resulting word list is compared with the expected one. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From X86Lib Require Import X86Base X86Lib.
Import ListNotations.
Local Open Scope Z_scope.

Section Net.
Variable Wf : Z -> Z -> Z.

Definition rowL (r : Z) : list Z := agen 8 (fun j => Wf r j).

(* the eight stored vectors in memory order: v0_0, v4_0, v0_1, v4_1, v0_2, v4_2, v0_3, v4_3 *)
Definition net32 : list Z :=
  let v0 := rowL 0 in let v1 := rowL 1 in let v2 := rowL 2 in let v3 := rowL 3 in
  let v4 := rowL 4 in let v5 := rowL 5 in let v6 := rowL 6 in let v7 := rowL 7 in
  let v01_02 := x86_mm256_unpacklo_epi64 v0 v1 in let v01_13 := x86_mm256_unpackhi_epi64 v0 v1 in
  let v23_02 := x86_mm256_unpacklo_epi64 v2 v3 in let v23_13 := x86_mm256_unpackhi_epi64 v2 v3 in
  let v45_02 := x86_mm256_unpacklo_epi64 v4 v5 in let v45_13 := x86_mm256_unpackhi_epi64 v4 v5 in
  let v67_02 := x86_mm256_unpacklo_epi64 v6 v7 in let v67_13 := x86_mm256_unpackhi_epi64 v6 v7 in
  let v0_0 := x86_mm256_permute2f128_si256 v01_02 v23_02 32 in
  let v0_1 := x86_mm256_permute2f128_si256 v01_13 v23_13 32 in
  let v0_2 := x86_mm256_permute2f128_si256 v01_02 v23_02 49 in
  let v0_3 := x86_mm256_permute2f128_si256 v01_13 v23_13 49 in
  let v4_0 := x86_mm256_permute2f128_si256 v45_02 v67_02 32 in
  let v4_1 := x86_mm256_permute2f128_si256 v45_13 v67_13 32 in
  let v4_2 := x86_mm256_permute2f128_si256 v45_02 v67_02 49 in
  let v4_3 := x86_mm256_permute2f128_si256 v45_13 v67_13 49 in
  v0_0 ++ v4_0 ++ v0_1 ++ v4_1 ++ v0_2 ++ v4_2 ++ v0_3 ++ v4_3.

Lemma net32_words : net32 = agen 64 (fun q => Wf ((q mod 16) / 2) (2 * (q / 16) + q mod 2)).
Proof. vm_compute. reflexivity. Qed.

End Net.

Lemma idx_arith : forall p, 0 <= p < 256 ->
  (p / 4 mod 16) / 2 = (p mod 64) / 8 /\ 4 * (2 * (p / 4 / 16) + p / 4 mod 2) + p mod 4 = 8 * (p / 64) + p mod 8.
Proof.
  intros p Hp.
  pose proof (Z.div_mod p 4 ltac:(lia)). pose proof (Z.mod_pos_bound p 4 ltac:(lia)).
  pose proof (Z.div_mod (p / 4) 16 ltac:(lia)). pose proof (Z.mod_pos_bound (p / 4) 16 ltac:(lia)).
  pose proof (Z.div_mod (p / 4) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (p / 4) 2 ltac:(lia)).
  pose proof (Z.div_mod p 64 ltac:(lia)). pose proof (Z.mod_pos_bound p 64 ltac:(lia)).
  pose proof (Z.div_mod p 8 ltac:(lia)). pose proof (Z.mod_pos_bound p 8 ltac:(lia)).
  pose proof (Z.div_mod (p mod 64) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (p mod 64) 8 ltac:(lia)).
  pose proof (Z.div_mod ((p / 4) mod 16) 2 ltac:(lia)). pose proof (Z.mod_pos_bound ((p / 4) mod 16) 2 ltac:(lia)).
  split; lia.
Qed.

(* bytes: row r byte b is [Bf r b] (a byte value); the loaded word j of row r is its little-endian pack *)
Theorem net32_bytes : forall (Bf : Z -> Z -> Z), (forall r b, 0 <= Bf r b < 256) ->
  x86_store_bytes_u (net32 (fun r j => pk4 (Bf r (4 * j)) (Bf r (4 * j + 1)) (Bf r (4 * j + 2)) (Bf r (4 * j + 3)))) 256 =
  agen 256 (fun p => Bf ((p mod 64) / 8) (8 * (p / 64) + p mod 8)).
Proof.
  intros Bf HB.
  set (Wf := fun r j => pk4 (Bf r (4 * j)) (Bf r (4 * j + 1)) (Bf r (4 * j + 2)) (Bf r (4 * j + 3))).
  unfold x86_store_bytes_u. rewrite net32_words.
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite !Zlength_agen by lia. split; [ reflexivity | ].
  intros p Hp.
  {
    assert (Hq : 0 <= p / 4 < 64) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
    repeat (rewrite Znth_agen by (first [ lia | exact Hq ])).
    unfold Wf.
    pose proof (byte_pk4_all (Bf ((p / 4 mod 16) / 2) (4 * (2 * (p / 4 / 16) + p / 4 mod 2)))
                             (Bf ((p / 4 mod 16) / 2) (4 * (2 * (p / 4 / 16) + p / 4 mod 2) + 1))
                             (Bf ((p / 4 mod 16) / 2) (4 * (2 * (p / 4 / 16) + p / 4 mod 2) + 2))
                             (Bf ((p / 4 mod 16) / 2) (4 * (2 * (p / 4 / 16) + p / 4 mod 2) + 3))) as [B0 [B1 [B2 B3]]].
    assert (Hk : 0 <= p mod 4 < 4) by (apply Z.mod_pos_bound; lia).
    (* the byte index inside the row word: 4 * (2 * kb + h) + t = 8 * kb + 4 * h + t with p = 64 kb + 8 r + 4 h + t *)
    destruct (idx_arith p Hp) as [E1 E2].
    destruct (Z.eq_dec (p mod 4) 0) as [H0|H0]; [ | destruct (Z.eq_dec (p mod 4) 1) as [H1|H1]; [ | destruct (Z.eq_dec (p mod 4) 2) as [H2|H2] ] ].
    + rewrite H0. rewrite B0. rewrite E1. replace (4 * (2 * (p / 4 / 16) + p / 4 mod 2)) with (8 * (p / 64) + p mod 8) by lia.
      rewrite Z.mod_small by apply HB. reflexivity.
    + rewrite H1. rewrite B1. rewrite E1. replace (4 * (2 * (p / 4 / 16) + p / 4 mod 2) + 1) with (8 * (p / 64) + p mod 8) by lia.
      rewrite Z.mod_small by apply HB. reflexivity.
    + rewrite H2. rewrite B2. rewrite E1. replace (4 * (2 * (p / 4 / 16) + p / 4 mod 2) + 2) with (8 * (p / 64) + p mod 8) by lia.
      rewrite Z.mod_small by apply HB. reflexivity.
    + assert (H3 : p mod 4 = 3) by lia. rewrite H3. rewrite B3. rewrite E1.
      replace (4 * (2 * (p / 4 / 16) + p / 4 mod 2) + 3) with (8 * (p / 64) + p mod 8) by lia.
      rewrite Z.mod_small by apply HB. reflexivity.
}
Qed.

(* the same statement for any [Wf] that agrees pointwise with the byte packing (no functional extensionality needed) *)
Theorem net32_bytes_ext : forall (Wf Bf : Z -> Z -> Z), (forall r b, 0 <= Bf r b < 256) ->
  (forall r j, Wf r j = pk4 (Bf r (4 * j)) (Bf r (4 * j + 1)) (Bf r (4 * j + 2)) (Bf r (4 * j + 3))) ->
  x86_store_bytes_u (net32 Wf) 256 =
  agen 256 (fun p => Bf ((p mod 64) / 8) (8 * (p / 64) + p mod 8)).
Proof.
  intros Wf Bf HB HW.
  unfold x86_store_bytes_u. rewrite net32_words.
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite !Zlength_agen by lia. split; [ reflexivity | ].
  intros p Hp.
  {
    assert (Hq : 0 <= p / 4 < 64) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
    repeat (rewrite Znth_agen by (first [ lia | exact Hq ])).
    rewrite HW.
    pose proof (byte_pk4_all (Bf ((p / 4 mod 16) / 2) (4 * (2 * (p / 4 / 16) + p / 4 mod 2)))
                             (Bf ((p / 4 mod 16) / 2) (4 * (2 * (p / 4 / 16) + p / 4 mod 2) + 1))
                             (Bf ((p / 4 mod 16) / 2) (4 * (2 * (p / 4 / 16) + p / 4 mod 2) + 2))
                             (Bf ((p / 4 mod 16) / 2) (4 * (2 * (p / 4 / 16) + p / 4 mod 2) + 3))) as [B0 [B1 [B2 B3]]].
    assert (Hk : 0 <= p mod 4 < 4) by (apply Z.mod_pos_bound; lia).
    destruct (idx_arith p Hp) as [E1 E2].
    destruct (Z.eq_dec (p mod 4) 0) as [H0|H0]; [ | destruct (Z.eq_dec (p mod 4) 1) as [H1|H1]; [ | destruct (Z.eq_dec (p mod 4) 2) as [H2|H2] ] ].
    + rewrite H0. rewrite B0. rewrite E1. replace (4 * (2 * (p / 4 / 16) + p / 4 mod 2)) with (8 * (p / 64) + p mod 8) by lia.
      rewrite Z.mod_small by apply HB. reflexivity.
    + rewrite H1. rewrite B1. rewrite E1. replace (4 * (2 * (p / 4 / 16) + p / 4 mod 2) + 1) with (8 * (p / 64) + p mod 8) by lia.
      rewrite Z.mod_small by apply HB. reflexivity.
    + rewrite H2. rewrite B2. rewrite E1. replace (4 * (2 * (p / 4 / 16) + p / 4 mod 2) + 2) with (8 * (p / 64) + p mod 8) by lia.
      rewrite Z.mod_small by apply HB. reflexivity.
    + assert (H3 : p mod 4 = 3) by lia. rewrite H3. rewrite B3. rewrite E1.
      replace (4 * (2 * (p / 4 / 16) + p / 4 mod 2) + 3) with (8 * (p / 64) + p mod 8) by lia.
      rewrite Z.mod_small by apply HB. reflexivity.
  }
Qed.
