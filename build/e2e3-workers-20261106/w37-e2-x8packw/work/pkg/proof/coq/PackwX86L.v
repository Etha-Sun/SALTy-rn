(* Little-endian 64-bit slots of the K8 / K-remainder steps of the x86 kernel:
   set1_epi64x (conv_u64_s64 w) puts the low word of w in the even and the high word in the odd 32-bit lane; four of them are merged
   by blend_epi32 (0x0C, 0x30, 0xC0) into one vector whose 32 bytes are the little-endian bytes of w0 .. w3. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From X86Lib Require Import X86Base X86Lib.
From CommonLib Require Import CommonLibV170 CommonLibV171.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwX86K.
Local Open Scope Z_scope.

Lemma byte_lo_gen : forall w p m, 0 < p -> M32 = p * (256 * m) -> ((w mod M32) / p) mod 256 = (w / p) mod 256.
Proof.
  intros w p m Hp HM.
  assert (HM0 : 0 < M32) by (unfold M32; lia).
  pose proof (Z.div_mod w M32 ltac:(lia)) as DM.
  set (q := w / M32) in *. set (r := w mod M32) in *.
  assert (Hw : w = (256 * (m * q)) * p + r) by (rewrite DM at 1; rewrite HM; ring).
  assert (Hd : w / p = 256 * (m * q) + r / p).
  { rewrite Hw at 1. rewrite Z.div_add_l by lia. reflexivity. }
  rewrite Hd. replace (256 * (m * q) + r / p) with (r / p + (m * q) * 256) by ring.
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma byte_lo_t : forall w t, 0 <= t < 4 -> ((w mod M32) / 256 ^ t) mod 256 = (w / 256 ^ t) mod 256.
Proof.
  intros w t Ht.
  destruct (Z.eq_dec t 0) as [->|N0].
  - apply (byte_lo_gen w 1 (256 * 256 * 256)); [ lia | reflexivity ].
  - destruct (Z.eq_dec t 1) as [->|N1].
    + apply (byte_lo_gen w 256 (256 * 256)); [ lia | reflexivity ].
    + destruct (Z.eq_dec t 2) as [->|N2].
      * apply (byte_lo_gen w 65536 256); [ lia | reflexivity ].
      * assert (t = 3) by lia. subst t.
        apply (byte_lo_gen w 16777216 1); [ lia | reflexivity ].
Qed.

Lemma byte_hi_t : forall w t, 0 <= t < 4 -> (((w / M32) mod M32) / 256 ^ t) mod 256 = (w / 256 ^ (4 + t)) mod 256.
Proof.
  intros w t Ht.
  rewrite (byte_lo_t (w / M32) t Ht).
  rewrite Z.div_div by (first [ apply Z.pow_pos_nonneg; lia | unfold M32; lia ]).
  replace (M32 * 256 ^ t) with (256 ^ (4 + t)); [ reflexivity | ].
  rewrite Z.pow_add_r by lia. reflexivity.
Qed.

(* the lanes of a broadcast 64-bit word *)
Lemma conv_lane0 : forall w, 0 <= w < 18446744073709551616 -> conv_u64_s64 w mod M32 = w mod M32.
Proof.
  intros w Hw. unfold conv_u64_s64. destruct (w <? 9223372036854775808) eqn:E; [ reflexivity | ].
  replace (w - 18446744073709551616) with (w + (-M32) * M32) by (unfold M32; lia).
  rewrite Z.mod_add by (unfold M32; lia). reflexivity.
Qed.

Lemma conv_lane1 : forall w, 0 <= w < 18446744073709551616 -> (conv_u64_s64 w / M32) mod M32 = (w / M32) mod M32.
Proof.
  intros w Hw. unfold conv_u64_s64. destruct (w <? 9223372036854775808) eqn:E; [ reflexivity | ].
  replace (w - 18446744073709551616) with (w + (-M32) * M32) by (unfold M32; lia).
  rewrite Z.div_add by (unfold M32; lia).
  replace (w / M32 + - M32) with (w / M32 + (-1) * M32) by ring.
  rewrite Z.mod_add by (unfold M32; lia). reflexivity.
Qed.

(* digits of le_word *)
Lemma le_word_aux_digit : forall k (T : list Z) i t, (t < k)%nat ->
  (le_word_aux T i k / 256 ^ Z.of_nat t) mod 256 = Znth (i + Z.of_nat t) T 0 mod 256.
Proof.
  induction k as [|k IH]; intros T i t Hl; [ lia | ].
  cbn [le_word_aux].
  destruct t as [|t'].
  - cbn [Z.of_nat]. rewrite Z.pow_0_r, Z.div_1_r. replace (i + 0) with i by lia.
    replace (Znth i T 0 mod 256 + 256 * le_word_aux T (i + 1) k) with (Znth i T 0 mod 256 + (le_word_aux T (i + 1) k) * 256) by ring.
    rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
  - assert (Hp : 256 ^ Z.of_nat (S t') = 256 * 256 ^ Z.of_nat t').
    { rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia. ring. }
    rewrite Hp.
    assert (Hd : (Znth i T 0 mod 256 + 256 * le_word_aux T (i + 1) k) / (256 * 256 ^ Z.of_nat t') = le_word_aux T (i + 1) k / 256 ^ Z.of_nat t').
    { rewrite <- Z.div_div by (first [ lia | apply Z.pow_pos_nonneg; lia ]).
      replace (Znth i T 0 mod 256 + 256 * le_word_aux T (i + 1) k) with (Znth i T 0 mod 256 + (le_word_aux T (i + 1) k) * 256) by ring.
      rewrite Z.div_add by lia.
      assert (Hz : Znth i T 0 mod 256 / 256 = 0) by (apply Z.div_small; apply Z.mod_pos_bound; lia).
      rewrite Hz. reflexivity. }
    rewrite Hd.
    rewrite (IH T (i + 1) t' ltac:(lia)).
    replace (i + 1 + Z.of_nat t') with (i + Z.of_nat (S t')) by (rewrite Nat2Z.inj_succ; lia).
    reflexivity.
Qed.

Lemma le_word_digit : forall (T : list Z) i n t, 0 <= t < n ->
  (le_word T i n / 256 ^ t) mod 256 = Znth (i + t) T 0 mod 256.
Proof.
  intros T i n t Ht. unfold le_word.
  pose proof (le_word_aux_digit (Z.to_nat n) T i (Z.to_nat t) ltac:(lia)) as H.
  rewrite !Z2Nat.id in H by lia. exact H.
Qed.

Lemma le_word_digit_hi : forall (T : list Z) i n t, 0 <= n -> n <= t -> (le_word T i n / 256 ^ t) mod 256 = 0.
Proof.
  intros T i n t Hn Ht.
  pose proof (le_word_range T i n Hn) as [H0 H1].
  assert (Hp : 256 ^ n <= 256 ^ t) by (apply Z.pow_le_mono_r; lia).
  assert (Hq : le_word T i n / 256 ^ t = 0).
  { apply Z.div_small. split; [ exact H0 | lia ]. }
  rewrite Hq. reflexivity.
Qed.

Definition k8_vec (w0 w1 w2 w3 : Z) : list Z :=
  x86_mm256_blend_epi32 (x86_mm256_blend_epi32 (x86_mm256_blend_epi32 (x86_mm256_set1_epi64x (conv_u64_s64 w0)) (x86_mm256_set1_epi64x (conv_u64_s64 w1)) 12)
    (x86_mm256_set1_epi64x (conv_u64_s64 w2)) 48) (x86_mm256_set1_epi64x (conv_u64_s64 w3)) 192.

Lemma k8_lane : forall w0 w1 w2 w3 q, 0 <= w0 < 18446744073709551616 -> 0 <= w1 < 18446744073709551616 ->
  0 <= w2 < 18446744073709551616 -> 0 <= w3 < 18446744073709551616 -> 0 <= q < 8 ->
  Znth q (k8_vec w0 w1 w2 w3) 0 =
  (if q mod 2 =? 0 then Znth (q / 2) (w0 :: w1 :: w2 :: w3 :: nil) 0 mod M32 else (Znth (q / 2) (w0 :: w1 :: w2 :: w3 :: nil) 0 / M32) mod M32).
Proof.
  intros w0 w1 w2 w3 q H0 H1 H2 H3 Hq.
  unfold k8_vec, x86_mm256_blend_epi32, x86_mm256_set1_epi64x.
  rewrite Znth_agen by lia.
  rewrite Znth_agen by lia.
  destruct (Z.eq_dec q 0) as [->|N0]; [ cbn; rewrite ?conv_lane0 by assumption; reflexivity | ].
  destruct (Z.eq_dec q 1) as [->|N1]; [ cbn; rewrite ?conv_lane1 by assumption; reflexivity | ].
  destruct (Z.eq_dec q 2) as [->|N2]; [ cbn; rewrite ?conv_lane0 by assumption; reflexivity | ].
  destruct (Z.eq_dec q 3) as [->|N3]; [ cbn; rewrite ?conv_lane1 by assumption; reflexivity | ].
  destruct (Z.eq_dec q 4) as [->|N4]; [ cbn; rewrite ?conv_lane0 by assumption; reflexivity | ].
  destruct (Z.eq_dec q 5) as [->|N5]; [ cbn; rewrite ?conv_lane1 by assumption; reflexivity | ].
  destruct (Z.eq_dec q 6) as [->|N6]; [ cbn; rewrite ?conv_lane0 by assumption; reflexivity | ].
  assert (q = 7) by lia. subst q. cbn; rewrite ?conv_lane1 by assumption; reflexivity.
Qed.

Lemma k8_bytes : forall w0 w1 w2 w3, 0 <= w0 < 18446744073709551616 -> 0 <= w1 < 18446744073709551616 ->
  0 <= w2 < 18446744073709551616 -> 0 <= w3 < 18446744073709551616 ->
  x86_store_bytes_u (k8_vec w0 w1 w2 w3) 32 =
  agen 32 (fun k => (Znth (k / 8) (w0 :: w1 :: w2 :: w3 :: nil) 0 / 256 ^ (k mod 8)) mod 256).
Proof.
  intros w0 w1 w2 w3 H0 H1 H2 H3.
  unfold x86_store_bytes_u.
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite !Zlength_agen by lia. split; [ reflexivity | ].
  intros k Hk. rewrite !Znth_agen by lia.
  assert (Hq : 0 <= k / 4 < 8) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
  rewrite (k8_lane w0 w1 w2 w3 (k / 4) H0 H1 H2 H3 Hq).
  set (ws := w0 :: w1 :: w2 :: w3 :: nil).
  assert (Hr : 0 <= k / 8 < 4) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
  assert (Hw : 0 <= Znth (k / 8) ws 0 < 18446744073709551616).
  { unfold ws. destruct (Z.eq_dec (k / 8) 0) as [E|N0]; [ rewrite E; change (Znth 0 (w0 :: w1 :: w2 :: w3 :: nil) 0) with w0; lia | ].
    destruct (Z.eq_dec (k / 8) 1) as [E|N1]; [ rewrite E; change (Znth 1 (w0 :: w1 :: w2 :: w3 :: nil) 0) with w1; lia | ].
    destruct (Z.eq_dec (k / 8) 2) as [E|N2]; [ rewrite E; change (Znth 2 (w0 :: w1 :: w2 :: w3 :: nil) 0) with w2; lia | ].
    assert (E : k / 8 = 3) by lia. rewrite E. change (Znth 3 (w0 :: w1 :: w2 :: w3 :: nil) 0) with w3. lia. }
  assert (Hqh : k / 4 / 2 = k / 8) by (rewrite Z.div_div by lia; reflexivity).
  rewrite Hqh.
  unfold byte.
  assert (Ht : 0 <= k mod 4 < 4) by (apply Z.mod_pos_bound; lia).
  assert (Hpar : (k / 4) mod 2 = 0 \/ (k / 4) mod 2 = 1) by (pose proof (Z.mod_pos_bound (k / 4) 2 ltac:(lia)); lia).
  destruct Hpar as [P|P].
  - rewrite P. cbn [Z.eqb]. rewrite byte_lo_t by exact Ht.
    replace (k mod 8) with (k mod 4) by (pose proof (Z.div_mod (k / 4) 2 ltac:(lia)); pose proof (Z.div_mod k 4 ltac:(lia)); pose proof (Z.div_mod k 8 ltac:(lia)); pose proof (Z.mod_pos_bound k 8 ltac:(lia)); nia).
    reflexivity.
  - rewrite P. cbn [Z.eqb]. rewrite byte_hi_t by exact Ht.
    replace (k mod 8) with (4 + k mod 4) by (pose proof (Z.div_mod (k / 4) 2 ltac:(lia)); pose proof (Z.div_mod k 4 ltac:(lia)); pose proof (Z.div_mod k 8 ltac:(lia)); pose proof (Z.mod_pos_bound k 8 ltac:(lia)); nia).
    reflexivity.
Qed.

Lemma row_byte : forall (X : list Z) o d j, (forall i, 0 <= Znth i X 0 < 256) -> 0 <= j < 8 ->
  (le_word X (o + d) 8 / 256 ^ j) mod 256 = Znth (o + d + j) X 0.
Proof.
  intros X o d j HX Hj. rewrite le_word_digit by lia.
  apply Z.mod_small. apply HX.
Qed.

Lemma k8_slice_eq : forall (X : list Z) kc d O0 O1 O2 O3 O4 O5 O6 O7,
  (forall i, 0 <= Znth i X 0 < 256) -> 0 <= d -> d mod 8 = 0 -> d + 8 <= kc ->
  x86_store_bytes_u (k8_vec (le_word X (O0 + d) 8) (le_word X (O1 + d) 8) (le_word X (O2 + d) 8) (le_word X (O3 + d) 8)) 32 ++
  x86_store_bytes_u (k8_vec (le_word X (O4 + d) 8) (le_word X (O5 + d) 8) (le_word X (O6 + d) 8) (le_word X (O7 + d) 8)) 32 =
  sublist (8 * d) (8 * d + 64) (pack_k8 kc X O0 O1 O2 O3 O4 O5 O6 O7).
Proof.
  intros X kc d O0 O1 O2 O3 O4 O5 O6 O7 HX Hd Hm Hk.
  pose proof (Z.div_mod d 8 ltac:(lia)) as DM.
  assert (Hdd : 8 * d = 64 * (d / 8)) by lia.
  assert (Hw := pack_k8_win X kc (d / 8) 1 O0 O1 O2 O3 O4 O5 O6 O7 ltac:(lia) ltac:(lia) ltac:(lia)).
  replace (64 * (d / 8 + 1)) with (8 * d + 64) in Hw by lia.
  rewrite <- Hdd in Hw. rewrite Hw.
  rewrite (k8_bytes (le_word X (O0 + d) 8) (le_word X (O1 + d) 8) (le_word X (O2 + d) 8) (le_word X (O3 + d) 8)
    (le_word_range64 X _) (le_word_range64 X _) (le_word_range64 X _) (le_word_range64 X _)).
  rewrite (k8_bytes (le_word X (O4 + d) 8) (le_word X (O5 + d) 8) (le_word X (O6 + d) 8) (le_word X (O7 + d) 8)
    (le_word_range64 X _) (le_word_range64 X _) (le_word_range64 X _) (le_word_range64 X _)).
  apply (proj2 (list_eq_ext _ _ 0)).
  assert (HLA : Zlength (agen 32 (fun k => (Znth (k / 8) (le_word X (O0 + d) 8 :: le_word X (O1 + d) 8 :: le_word X (O2 + d) 8 :: le_word X (O3 + d) 8 :: nil) 0 / 256 ^ (k mod 8)) mod 256)) = 32)
    by (apply Zlength_agen; lia).
  rewrite Zlength_app, HLA, !Zlength_agen by lia. rewrite Zlength_zgen by lia.
  split; [ reflexivity | ].
  intros p Hp. rewrite Znth_zgen by lia.
  assert (Hr : 0 <= p / 8 < 8) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
  assert (Hj : 0 <= p mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  assert (Hp64 : p / 64 = 0) by (apply Z.div_small; lia).
  assert (Hpm : p mod 64 = p) by (apply Z.mod_small; lia).
  rewrite Hp64, Hpm.
  destruct (Z_lt_dec p 32) as [Hl|Hl].
  - rewrite (app_Znth1 0 _ _ p) by lia.
    rewrite Znth_agen by lia.
    set (j := p mod 8) in *.
    assert (Hk8 : p / 8 < 4) by (apply Z.div_lt_upper_bound; lia).
    destruct (Z.eq_dec (p / 8) 0) as [E0|N0].
    + rewrite E0. change (Znth 0 (le_word X (O0 + d) 8 :: le_word X (O1 + d) 8 :: le_word X (O2 + d) 8 :: le_word X (O3 + d) 8 :: nil) 0) with (le_word X (O0 + d) 8). change (Znth 0 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O0.
      rewrite row_byte by (first [ exact HX | lia ]). f_equal. lia.
    + destruct (Z.eq_dec (p / 8) 1) as [E1|N1].
      * rewrite E1. change (Znth 1 (le_word X (O0 + d) 8 :: le_word X (O1 + d) 8 :: le_word X (O2 + d) 8 :: le_word X (O3 + d) 8 :: nil) 0) with (le_word X (O1 + d) 8). change (Znth 1 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O1.
        rewrite row_byte by (first [ exact HX | lia ]). f_equal. lia.
      * destruct (Z.eq_dec (p / 8) 2) as [E2|N2].
        -- rewrite E2. change (Znth 2 (le_word X (O0 + d) 8 :: le_word X (O1 + d) 8 :: le_word X (O2 + d) 8 :: le_word X (O3 + d) 8 :: nil) 0) with (le_word X (O2 + d) 8). change (Znth 2 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O2.
           rewrite row_byte by (first [ exact HX | lia ]). f_equal. lia.
        -- assert (E3 : p / 8 = 3) by lia.
           rewrite E3. change (Znth 3 (le_word X (O0 + d) 8 :: le_word X (O1 + d) 8 :: le_word X (O2 + d) 8 :: le_word X (O3 + d) 8 :: nil) 0) with (le_word X (O3 + d) 8). change (Znth 3 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O3.
           rewrite row_byte by (first [ exact HX | lia ]). f_equal. lia.
  - rewrite (app_Znth2 0 _ _ p) by lia.
    rewrite HLA.
    rewrite Znth_agen by lia.
    set (j := p mod 8) in *.
    assert (Hj2 : (p - 32) mod 8 = j) by (subst j; replace (p - 32) with (p + (-4) * 8) by lia; rewrite Z.mod_add by lia; reflexivity).
    assert (Hq2 : (p - 32) / 8 = p / 8 - 4) by (replace (p - 32) with (p + (-4) * 8) by lia; rewrite Z.div_add by lia; lia).
    rewrite Hj2, Hq2.
    assert (Hk8 : 4 <= p / 8) by (apply Z.div_le_lower_bound; lia).
    destruct (Z.eq_dec (p / 8) 4) as [E0|N0].
    + rewrite E0. change (Znth (4 - 4) (le_word X (O4 + d) 8 :: le_word X (O5 + d) 8 :: le_word X (O6 + d) 8 :: le_word X (O7 + d) 8 :: nil) 0) with (le_word X (O4 + d) 8). change (Znth 4 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O4.
      rewrite row_byte by (first [ exact HX | lia ]). f_equal. lia.
    + destruct (Z.eq_dec (p / 8) 5) as [E1|N1].
      * rewrite E1. change (Znth (5 - 4) (le_word X (O4 + d) 8 :: le_word X (O5 + d) 8 :: le_word X (O6 + d) 8 :: le_word X (O7 + d) 8 :: nil) 0) with (le_word X (O5 + d) 8). change (Znth 5 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O5.
        rewrite row_byte by (first [ exact HX | lia ]). f_equal. lia.
      * destruct (Z.eq_dec (p / 8) 6) as [E2|N2].
        -- rewrite E2. change (Znth (6 - 4) (le_word X (O4 + d) 8 :: le_word X (O5 + d) 8 :: le_word X (O6 + d) 8 :: le_word X (O7 + d) 8 :: nil) 0) with (le_word X (O6 + d) 8). change (Znth 6 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O6.
           rewrite row_byte by (first [ exact HX | lia ]). f_equal. lia.
        -- assert (E3 : p / 8 = 7) by lia.
           rewrite E3. change (Znth (7 - 4) (le_word X (O4 + d) 8 :: le_word X (O5 + d) 8 :: le_word X (O6 + d) 8 :: le_word X (O7 + d) 8 :: nil) 0) with (le_word X (O7 + d) 8). change (Znth 7 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O7.
           rewrite row_byte by (first [ exact HX | lia ]). f_equal. lia.
Qed.

(* the last (partial) tile: bytes past kc are zero *)
Lemma pack_k8_last : forall (X : list Z) kc d k O0 O1 O2 O3 O4 O5 O6 O7,
  1 <= k <= 7 -> d + k = kc -> d mod 8 = 0 -> 0 <= d ->
  sublist (8 * d) (8 * d + 64) (pack_k8 kc X O0 O1 O2 O3 O4 O5 O6 O7) =
  zgen 64 (fun p => if p mod 8 <? k then Znth (Znth ((p mod 64) / 8) (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0 + (d + p mod 8)) X 0 else 0).
Proof.
  intros X kc d k O0 O1 O2 O3 O4 O5 O6 O7 Hk Hdk Hm Hd.
  pose proof (Z.div_mod d 8 ltac:(lia)) as DM.
  assert (Hkb : kbc kc = d / 8 + 1).
  { unfold kbc. replace (kc + 7) with (d + k + 7) by lia.
    pose proof (Z.div_mod (d + k + 7) 8 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound (d + k + 7) 8 ltac:(lia)) as B2. lia. }
  assert (HP : Zlength (pack_k8 kc X O0 O1 O2 O3 O4 O5 O6 O7) = 64 * kbc kc) by (apply Zlength_pack_k8; lia).
  assert (Hdd : 8 * d = 64 * (d / 8)) by lia.
  apply (proj2 (list_eq_ext _ _ 0)).
  rewrite Zlength_sublist by lia. rewrite Zlength_zgen by lia. split; [ lia | ].
  intros p Hp.
  rewrite Znth_sublist by lia.
  rewrite Znth_zgen by lia.
  unfold pack_k8. rewrite Znth_zgen by lia. cbv beta zeta.
  assert (E1 : (p + 8 * d) / 64 = d / 8 + p / 64).
  { replace (p + 8 * d) with (p + (d / 8) * 64) by lia. rewrite Z.div_add by lia. lia. }
  assert (E2 : (p + 8 * d) mod 64 = p mod 64).
  { replace (p + 8 * d) with (p + (d / 8) * 64) by lia. rewrite Z.mod_add by lia. reflexivity. }
  assert (E3 : (p + 8 * d) mod 8 = p mod 8).
  { replace (p + 8 * d) with (p + d * 8) by lia. rewrite Z.mod_add by lia. reflexivity. }
  rewrite E1, E2, E3.
  assert (Hp64 : p / 64 = 0) by (apply Z.div_small; lia).
  assert (Hpm : p mod 64 = p) by (apply Z.mod_small; lia).
  rewrite Hp64, Hpm.
  assert (Hc : ((d / 8 + 0) * 8 + p mod 8 <? kc) = (p mod 8 <? k)).
  { destruct (p mod 8 <? k) eqn:Eb.
    - apply Z.ltb_lt in Eb. apply Z.ltb_lt. lia.
    - apply Z.ltb_ge in Eb. apply Z.ltb_ge. lia. }
  rewrite Hc.
  destruct (p mod 8 <? k) eqn:Eb; [ | reflexivity ].
  f_equal. replace ((d / 8 + 0) * 8) with d by lia. lia.
Qed.

Lemma krem_slice_eq : forall (X : list Z) kc d k O0 O1 O2 O3 O4 O5 O6 O7,
  (forall i, 0 <= Znth i X 0 < 256) -> 1 <= k <= 7 -> d + k = kc -> d mod 8 = 0 -> 0 <= d ->
  x86_store_bytes_u (k8_vec (le_word X (O0 + d) k) (le_word X (O1 + d) k) (le_word X (O2 + d) k) (le_word X (O3 + d) k)) 32 ++
  x86_store_bytes_u (k8_vec (le_word X (O4 + d) k) (le_word X (O5 + d) k) (le_word X (O6 + d) k) (le_word X (O7 + d) k)) 32 =
  sublist (8 * d) (8 * d + 64) (pack_k8 kc X O0 O1 O2 O3 O4 O5 O6 O7).
Proof.
  intros X kc d k O0 O1 O2 O3 O4 O5 O6 O7 HX Hk Hdk Hm Hd.
  rewrite (pack_k8_last X kc d k O0 O1 O2 O3 O4 O5 O6 O7 Hk Hdk Hm Hd).
  assert (Hr : forall o, 0 <= le_word X (o + d) k < 18446744073709551616).
  { intros o. pose proof (le_word_range X (o + d) k ltac:(lia)) as [A B].
    assert (256 ^ k <= 256 ^ 8) by (apply Z.pow_le_mono_r; lia). split; [ exact A | ].
    change (256 ^ 8) with 18446744073709551616 in *. lia. }
  rewrite (k8_bytes (le_word X (O0 + d) k) (le_word X (O1 + d) k) (le_word X (O2 + d) k) (le_word X (O3 + d) k) (Hr _) (Hr _) (Hr _) (Hr _)).
  rewrite (k8_bytes (le_word X (O4 + d) k) (le_word X (O5 + d) k) (le_word X (O6 + d) k) (le_word X (O7 + d) k) (Hr _) (Hr _) (Hr _) (Hr _)).
  apply (proj2 (list_eq_ext _ _ 0)).
  assert (HLA : Zlength (agen 32 (fun q => (Znth (q / 8) (le_word X (O0 + d) k :: le_word X (O1 + d) k :: le_word X (O2 + d) k :: le_word X (O3 + d) k :: nil) 0 / 256 ^ (q mod 8)) mod 256)) = 32)
    by (apply Zlength_agen; lia).
  rewrite Zlength_app, HLA, !Zlength_agen by lia. rewrite Zlength_zgen by lia.
  split; [ reflexivity | ].
  intros p Hp. rewrite Znth_zgen by lia.
  assert (Hj : 0 <= p mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  assert (Hrr : 0 <= p / 8 < 8) by (split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]).
  assert (Hpm : p mod 64 = p) by (apply Z.mod_small; lia).
  rewrite Hpm.
  (* every row: digit j of le_word .. k is the byte if j < k, otherwise 0 *)
  assert (Hrow : forall o j, 0 <= j < 8 -> (le_word X (o + d) k / 256 ^ j) mod 256 = if j <? k then Znth (o + d + j) X 0 else 0).
  { intros o j Hjj. destruct (j <? k) eqn:Eb.
    - apply Z.ltb_lt in Eb. rewrite le_word_digit by lia. apply Z.mod_small. apply HX.
    - apply Z.ltb_ge in Eb. apply le_word_digit_hi; lia. }
  destruct (Z_lt_dec p 32) as [Hl|Hl].
  - rewrite (app_Znth1 0 _ _ p) by lia.
    rewrite Znth_agen by lia.
    set (j := p mod 8) in *.
    assert (Hk8 : p / 8 < 4) by (apply Z.div_lt_upper_bound; lia).
    destruct (Z.eq_dec (p / 8) 0) as [E0|N0].
    + rewrite E0. change (Znth 0 (le_word X (O0 + d) k :: le_word X (O1 + d) k :: le_word X (O2 + d) k :: le_word X (O3 + d) k :: nil) 0) with (le_word X (O0 + d) k). change (Znth 0 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O0.
      rewrite Hrow by lia. destruct (j <? k); [ f_equal; lia | reflexivity ].
    + destruct (Z.eq_dec (p / 8) 1) as [E1|N1].
      * rewrite E1. change (Znth 1 (le_word X (O0 + d) k :: le_word X (O1 + d) k :: le_word X (O2 + d) k :: le_word X (O3 + d) k :: nil) 0) with (le_word X (O1 + d) k). change (Znth 1 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O1.
        rewrite Hrow by lia. destruct (j <? k); [ f_equal; lia | reflexivity ].
      * destruct (Z.eq_dec (p / 8) 2) as [E2|N2].
        -- rewrite E2. change (Znth 2 (le_word X (O0 + d) k :: le_word X (O1 + d) k :: le_word X (O2 + d) k :: le_word X (O3 + d) k :: nil) 0) with (le_word X (O2 + d) k). change (Znth 2 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O2.
           rewrite Hrow by lia. destruct (j <? k); [ f_equal; lia | reflexivity ].
        -- assert (E3 : p / 8 = 3) by lia.
           rewrite E3. change (Znth 3 (le_word X (O0 + d) k :: le_word X (O1 + d) k :: le_word X (O2 + d) k :: le_word X (O3 + d) k :: nil) 0) with (le_word X (O3 + d) k). change (Znth 3 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O3.
           rewrite Hrow by lia. destruct (j <? k); [ f_equal; lia | reflexivity ].
  - rewrite (app_Znth2 0 _ _ p) by lia.
    rewrite HLA.
    rewrite Znth_agen by lia.
    set (j := p mod 8) in *.
    assert (Hj2 : (p - 32) mod 8 = j) by (subst j; replace (p - 32) with (p + (-4) * 8) by lia; rewrite Z.mod_add by lia; reflexivity).
    assert (Hq2 : (p - 32) / 8 = p / 8 - 4) by (replace (p - 32) with (p + (-4) * 8) by lia; rewrite Z.div_add by lia; lia).
    rewrite Hj2, Hq2.
    assert (Hk8 : 4 <= p / 8) by (apply Z.div_le_lower_bound; lia).
    destruct (Z.eq_dec (p / 8) 4) as [E0|N0].
    + rewrite E0. change (Znth (4 - 4) (le_word X (O4 + d) k :: le_word X (O5 + d) k :: le_word X (O6 + d) k :: le_word X (O7 + d) k :: nil) 0) with (le_word X (O4 + d) k). change (Znth 4 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O4.
      rewrite Hrow by lia. destruct (j <? k); [ f_equal; lia | reflexivity ].
    + destruct (Z.eq_dec (p / 8) 5) as [E1|N1].
      * rewrite E1. change (Znth (5 - 4) (le_word X (O4 + d) k :: le_word X (O5 + d) k :: le_word X (O6 + d) k :: le_word X (O7 + d) k :: nil) 0) with (le_word X (O5 + d) k). change (Znth 5 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O5.
        rewrite Hrow by lia. destruct (j <? k); [ f_equal; lia | reflexivity ].
      * destruct (Z.eq_dec (p / 8) 6) as [E2|N2].
        -- rewrite E2. change (Znth (6 - 4) (le_word X (O4 + d) k :: le_word X (O5 + d) k :: le_word X (O6 + d) k :: le_word X (O7 + d) k :: nil) 0) with (le_word X (O6 + d) k). change (Znth 6 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O6.
           rewrite Hrow by lia. destruct (j <? k); [ f_equal; lia | reflexivity ].
        -- assert (E3 : p / 8 = 7) by lia.
           rewrite E3. change (Znth (7 - 4) (le_word X (O4 + d) k :: le_word X (O5 + d) k :: le_word X (O6 + d) k :: le_word X (O7 + d) k :: nil) 0) with (le_word X (O7 + d) k). change (Znth 7 (O0 :: O1 :: O2 :: O3 :: O4 :: O5 :: O6 :: O7 :: nil) 0) with O7.
           rewrite Hrow by lia. destruct (j <? k); [ f_equal; lia | reflexivity ].
Qed.

(* the clamped row pointers of the NC remainder block stay inside the weights *)
Lemma win_bound : forall gg nc kc n m gp, 0 <= kc -> 0 <= gg -> gg + 1 <= gp -> 0 <= m -> m <= n - 1 -> n <= nc -> 1 <= n ->
  0 <= gg * nc * kc + (nc - n) * kc + m * kc /\ gg * nc * kc + (nc - n) * kc + m * kc + kc <= gp * nc * kc.
Proof.
  intros gg nc kc n m gp Hk Hg Hgp Hm Hmn Hn Hn1.
  assert (Hnc : 0 <= nc) by lia.
  assert (H1 : gg * nc + (nc - n) + m + 1 <= gp * nc).
  { assert (E : (gg + 1) * nc <= gp * nc) by (apply Z.mul_le_mono_nonneg_r; lia). rewrite Z.mul_add_distr_r in E. lia. }
  assert (H2 : (gg * nc + (nc - n) + m + 1) * kc <= gp * nc * kc) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (E2 : (gg * nc + (nc - n) + m + 1) * kc = gg * nc * kc + (nc - n) * kc + m * kc + kc) by ring.
  assert (H3 : 0 <= gg * nc * kc) by (apply Z.mul_nonneg_nonneg; [ apply Z.mul_nonneg_nonneg; lia | lia ]).
  assert (H4 : 0 <= (nc - n) * kc) by (apply Z.mul_nonneg_nonneg; lia).
  assert (H5 : 0 <= m * kc) by (apply Z.mul_nonneg_nonneg; lia).
  split; lia.
Qed.

Lemma ofs3_nn : forall a b c, 0 <= a -> 0 <= b -> 0 <= c -> 0 <= ofs3 a b c.
Proof. intros. unfold ofs3. apply Z.mul_nonneg_nonneg; [ apply Z.mul_nonneg_nonneg | ]; assumption. Qed.

Lemma ofs2_nn : forall a b, 0 <= a -> 0 <= b -> 0 <= ofs2 a b.
Proof. intros. unfold ofs2. apply Z.mul_nonneg_nonneg; assumption. Qed.
