(* Array-level lemmas for the remainder-block bias header of the x86 unit: byte cells <-> 32-bit word cells (undefined), 3-way split of the bias array. *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From VektoRvv Require Import RvvModel RvvArray.
From CommonLib Require Import CommonLibV170 CommonLibV171.
From PackwRef Require Import PackwRef PackwK PackwLemmas.
From PackwRef Require Import PackwX86.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

Lemma uc4_ui1 : forall p, p mod 4 = 0 -> UCharArray.undef_full p 4 |-- UIntArray.undef_full p 1.
Proof.
  intros p Hp.
  unfold UCharArray.undef_full, UIntArray.undef_full, store_undef_array.
  simpl.
  pose proof (undef_store_uint_undef_store_char p) as [_ Hr].
  assert (Ha : aligned_4 p) by (unfold aligned_4; exact Hp).
  replace (p + 0) with p by lia.
  eapply derivable1_trans; [ | eapply derivable1_trans; [ apply Hr | ] ].
  - unfold undef_store_uchar, undef_store_char. entailer!.
  - entailer!.
Qed.

Lemma uc_ui_undef : forall n p, 0 <= n -> p mod 4 = 0 ->
  UCharArray.undef_full p (4 * n) |-- UIntArray.undef_full p n.
Proof.
  intros n p Hn Hp.
  assert (H : forall k : nat, UCharArray.undef_full p (4 * Z.of_nat k) |-- UIntArray.undef_full p (Z.of_nat k)).
  { induction k.
    - replace (4 * Z.of_nat 0) with 0 by lia. simpl Z.of_nat.
      rewrite UCharArray.undef_full_empty, UIntArray.undef_full_empty. apply derivable1_refl.
    - rewrite Nat2Z.inj_succ.
      replace (4 * Z.succ (Z.of_nat k)) with (4 * Z.of_nat k + 4) by lia.
      pose proof (UCharArray.undef_full_split_to_undef_full p (4 * Z.of_nat k) (4 * Z.of_nat k + 4) ltac:(lia)) as Hs.
      rewrite sizeof_uchar in Hs. replace (4 * Z.of_nat k + 4 - 4 * Z.of_nat k) with 4 in Hs by lia.
      sep_apply Hs. sep_apply IHk.
      sep_apply (uc4_ui1 (p + 4 * Z.of_nat k * 1) ltac:(rewrite Z.mul_1_r; rewrite Z.add_mod by lia; rewrite Hp; rewrite Z.mul_comm; rewrite Z.mod_mul by lia; reflexivity)).
      pose proof (UIntArray.undef_full_merge_to_undef_full p (Z.of_nat k) (Z.succ (Z.of_nat k)) ltac:(lia)) as Hm.
      rewrite sizeof_uint in Hm. replace (Z.succ (Z.of_nat k) - Z.of_nat k) with 1 in Hm by lia.
      replace (p + 4 * Z.of_nat k * 1) with (p + Z.of_nat k * 4) by lia.
      rewrite logic_equiv_sepcon_comm; exact Hm. }
  pose proof (H (Z.to_nat n)) as H1. rewrite Z2Nat.id in H1 by lia. exact H1.
Qed.

(* the bias array: window [s, s+n) cut out of the whole array (bpre / bpost carry the two sides) *)
Lemma bias_split3 : forall p (Bl : list Z) s n, 0 <= s -> 0 <= n -> s + n <= Zlength Bl ->
  UIntArray.full p (Zlength Bl) Bl |--
  bpre p s (sublist 0 s Bl) ** UIntArray.full (p + 4 * s + 0 * 4) n (sublist s (s + n) Bl) **
  bpost (p + 4 * s + n * 4) (Zlength Bl - s - n) (sublist (s + n) (Zlength Bl) Bl).
Proof.
  intros p Bl s n Hs Hn Hsn.
  unfold bpre, bpost.
  pose proof (UIntArray.full_split_to_full p s (Zlength Bl) Bl ltac:(lia)) as H1.
  rewrite sizeof_uint in H1.
  sep_apply H1.
  pose proof (UIntArray.full_split_to_full (p + s * 4) n (Zlength Bl - s) (sublist s (Zlength Bl) Bl) ltac:(lia)) as H2.
  rewrite sizeof_uint in H2.
  sep_apply H2.
  rewrite (Zsublist_Zsublist n (Zlength Bl) 0 s Bl) by lia.
  rewrite (Zsublist_Zsublist (Zlength Bl - s) (Zlength Bl) n s Bl) by lia.
  replace (0 + s) with s by lia. replace (n + s) with (s + n) by lia. replace (Zlength Bl - s + s) with (Zlength Bl) by lia.
  replace (p + 4 * s + 0 * 4) with (p + s * 4) by lia.
  replace (p + 4 * s + n * 4) with (p + s * 4 + n * 4) by lia.
  entailer!.
Qed.

Lemma le4_digits : forall a b c d v, 0 <= a < 256 -> 0 <= b < 256 -> 0 <= c < 256 -> 0 <= d < 256 ->
  v = a + 256 * b + 65536 * c + 16777216 * d ->
  v mod 256 = a /\ v / 256 mod 256 = b /\ v / 65536 mod 256 = c /\ v / 16777216 mod 256 = d.
Proof.
  intros a b c d v Ha Hb Hc Hd Hv.
  assert (E1 : v / 256 = b + 256 * c + 65536 * d) by (symmetry; apply Z.div_unique_pos with (r := a); lia).
  assert (E2 : v / 65536 = c + 256 * d) by (symmetry; apply Z.div_unique_pos with (r := (a + 256 * b)); lia).
  assert (E3 : v / 16777216 = d) by (symmetry; apply Z.div_unique_pos with (r := (a + 256 * b + 65536 * c)); lia).
  split; [ | split; [ | split ] ].
  - symmetry. apply Z.mod_unique_pos with (q := b + 256 * c + 65536 * d); lia.
  - rewrite E1. symmetry. apply Z.mod_unique_pos with (q := c + 256 * d); lia.
  - rewrite E2. symmetry. apply Z.mod_unique_pos with (q := d); lia.
  - rewrite E3. apply Z.mod_small; lia.
Qed.

Lemma byte_eqm_mod : forall z v, z mod 256 = v mod 256 -> Byte.eqm z (v mod 256).
Proof.
  intros z v H. unfold Byte.eqm, Zbits.eqmod. exists (z / 256).
  replace Byte.modulus with 256 by (vm_compute; reflexivity).
  pose proof (Z.div_mod z 256 ltac:(lia)). lia.
Qed.

(* a 32-bit word cell as four byte cells (little endian) *)
Lemma store_uint_bytes : forall p v, store_uint p v |--
  “ aligned_4 p ” && store_uchar p (v mod 256) ** store_uchar (p + 1) (v / 256 mod 256) **
  store_uchar (p + 2) (v / 65536 mod 256) ** store_uchar (p + 3) (v / 16777216 mod 256).
Proof.
  intros p v.
  unfold store_uint, store_4byte.
  Intros z1 z2 z3 z4.
  unfold isvalidptr_int in H.
  unfold merge_int in H0. unfold LittleEndian.merge_int in H0.
  assert (HM : Int.max_unsigned = 4294967295) by reflexivity.
  pose proof (Z.mod_pos_bound z1 256 ltac:(lia)) as B1.
  pose proof (Z.mod_pos_bound z2 256 ltac:(lia)) as B2.
  pose proof (Z.mod_pos_bound z3 256 ltac:(lia)) as B3.
  pose proof (Z.mod_pos_bound z4 256 ltac:(lia)) as B4.
  assert (Hv : v = z1 mod 256 + 256 * (z2 mod 256) + 65536 * (z3 mod 256) + 16777216 * (z4 mod 256)).
  { assert (E8 : 2 ^ 8 = 256) by reflexivity. assert (E16 : 2 ^ 16 = 65536) by reflexivity.
    assert (E24 : 2 ^ 24 = 16777216) by reflexivity. assert (E32 : 2 ^ 32 = 4294967296) by reflexivity.
    rewrite E8, E16, E24, E32 in H0.
    rewrite Z.mod_small in H0 by lia. lia. }
  destruct (le4_digits _ _ _ _ _ B1 B2 B3 B4 Hv) as (D1 & D2 & D3 & D4).
  unfold store_uchar.
  entailer!.
  - repeat (apply derivable1_sepcon_mono; [ apply store_byte_eqm; apply byte_eqm_mod; lia | ]).
    apply store_byte_eqm; apply byte_eqm_mod; lia.
  - unfold isvalidptr_char. destruct H as [[Hp0 [Hp1 _]] _]. lia.
  - assert (Byte.max_unsigned = 255) by reflexivity. pose proof (Z.mod_pos_bound (v / 16777216) 256 ltac:(lia)). lia.
  - unfold isvalidptr_char. destruct H as [[Hp0 [Hp1 _]] _]. lia.
  - assert (Byte.max_unsigned = 255) by reflexivity. pose proof (Z.mod_pos_bound (v / 65536) 256 ltac:(lia)). lia.
  - unfold isvalidptr_char. destruct H as [[Hp0 [Hp1 _]] _]. lia.
  - assert (Byte.max_unsigned = 255) by reflexivity. pose proof (Z.mod_pos_bound (v / 256) 256 ltac:(lia)). lia.
  - unfold isvalidptr_char. destruct H as [[Hp0 [Hp1 _]] _]. lia.
  - assert (Byte.max_unsigned = 255) by reflexivity. pose proof (Z.mod_pos_bound v 256 ltac:(lia)). lia.
Qed.

Lemma bow_cons : forall w W, bytes_of_words (w :: W) =
  (w mod 256) :: (w / 256 mod 256) :: (w / 65536 mod 256) :: (w / 16777216 mod 256) :: bytes_of_words W.
Proof. intros. unfold bytes_of_words, rv_vreinterpret_u32_u8. simpl flat_map. unfold rv_bytes_of_u32, u8. reflexivity. Qed.

Lemma sub01 : forall (w : Z) W, sublist 0 1 (w :: W) = w :: nil.
Proof. intros. unfold sublist. simpl. reflexivity. Qed.

Lemma sub1n : forall (w : Z) W n, n = Zlength W + 1 -> sublist 1 n (w :: W) = W.
Proof.
  intros w W n Hn. subst n. unfold sublist. simpl skipn.
  replace (Z.to_nat (Zlength W + 1)) with (S (length W)) by (rewrite Zlength_correct; lia).
  simpl firstn. rewrite firstn_all. reflexivity.
Qed.

Lemma ui1_to_uc4 : forall q w, UIntArray.full q 1 (w :: nil) |-- UCharArray.full q 4 (bytes_of_words (w :: nil)).
Proof.
  intros q w.
  rewrite bow_cons. simpl bytes_of_words.
  unfold UIntArray.full, UCharArray.full, store_array. simpl.
  replace (q + 0) with q by lia.
  sep_apply store_uint_bytes.
  entailer!.
Qed.

Lemma ui_to_uc : forall W p n, Zlength W = n -> UIntArray.full p n W |-- UCharArray.full p (4 * n) (bytes_of_words W).
Proof.
  induction W as [ | w W IH ]; intros p n Hn.
  - rewrite Zlength_nil in Hn. subst n. rewrite Z.mul_0_r.
    unfold bytes_of_words, rv_vreinterpret_u32_u8. simpl flat_map.
    rewrite UIntArray.full_empty, UCharArray.full_empty. apply derivable1_refl.
  - rewrite Zlength_cons in Hn. pose proof (Zlength_nonneg W).
    pose proof (UIntArray.full_split_to_full p 1 n (w :: W) ltac:(lia)) as H1.
    rewrite sizeof_uint in H1. rewrite sub01, (sub1n w W n ltac:(lia)) in H1.
    sep_apply H1.
    sep_apply ui1_to_uc4.
    sep_apply (IH (p + 1 * 4) (n - 1) ltac:(lia)).
    pose proof (UCharArray.full_merge_to_full p 4 (4 * n) (bytes_of_words (w :: nil)) (bytes_of_words W) ltac:(lia)) as H2.
    rewrite sizeof_uchar in H2.
    replace (4 * n - 4) with (4 * (n - 1)) in H2 by lia.
    replace (p + 4 * 1) with (p + 1 * 4) in H2 by lia.
    replace (bytes_of_words (w :: nil) ++ bytes_of_words W) with (bytes_of_words (w :: W)) in H2.
    + rewrite logic_equiv_sepcon_comm. exact H2.
    + rewrite bow_cons. simpl bytes_of_words. reflexivity.
Qed.

Lemma out_align : forall ob d blk, ob mod 4 = 0 -> blk mod 4 = 0 -> (ob + d * blk) mod 4 = 0.
Proof.
  intros ob d blk Ho Hb. rewrite Z.add_mod by lia. rewrite Z.mul_mod by lia. rewrite Ho, Hb. rewrite Z.mul_0_r. reflexivity.
Qed.

Lemma blk_align : forall K ex, ex mod 4 = 0 -> (32 + 64 * K + ex) mod 4 = 0.
Proof.
  intros K ex H. pose proof (Z.div_mod ex 4 ltac:(lia)).
  replace (32 + 64 * K + ex) with ((8 + 16 * K + ex / 4) * 4) by lia.
  apply Z.mod_mul. lia.
Qed.

Lemma ui_undef_one : forall q, UIntArray.undef_full q 1 |-- q # UInt |->_.
Proof.
  intros q. unfold UIntArray.undef_full, store_undef_array. simpl.
  replace (q + 0) with q by lia. entailer!.
Qed.

Lemma ui_undef_cons : forall q m, 1 <= m -> UIntArray.undef_full q m |-- q # UInt |->_ ** UIntArray.undef_full (q + 4) (m - 1).
Proof.
  intros q m Hm.
  pose proof (UIntArray.undef_full_split_to_undef_full q 1 m ltac:(lia)) as H.
  rewrite sizeof_uint in H. replace (q + 1 * 4) with (q + 4) in H by lia.
  sep_apply H. sep_apply ui_undef_one. entailer!.
Qed.

Lemma ui_undef_cons_inv : forall q m, 1 <= m -> q # UInt |->_ ** UIntArray.undef_full (q + 4) (m - 1) |-- UIntArray.undef_full q m.
Proof.
  intros q m Hm.
  pose proof (UIntArray.undef_full_merge_to_undef_full q 1 m ltac:(lia)) as H.
  rewrite sizeof_uint in H. replace (q + 1 * 4) with (q + 4) in H by lia.
  assert (Hq : q # UInt |->_ |-- UIntArray.undef_full q 1).
  { unfold UIntArray.undef_full, store_undef_array. simpl. replace (q + 0) with q by lia. entailer!. }
  sep_apply Hq. exact H.
Qed.

Lemma sub_snoc : forall (Bl : list Z) S ni, 0 <= S -> 0 <= ni -> S + ni + 1 <= Zlength Bl ->
  sublist S (S + ni + 1) Bl = sublist S (S + ni) Bl ++ Znth (S + ni) Bl 0 :: nil.
Proof.
  intros Bl S ni HS Hni Hl.
  rewrite (sublist_split S (S + ni + 1) (S + ni) Bl) by lia.
  f_equal. apply sublist_single. lia.
Qed.

Lemma ui_full_snoc : forall q m (L : list Z) v, Zlength L = m ->
  UIntArray.full q m L ** (q + m * 4) # UInt |-> v |-- UIntArray.full q (m + 1) (L ++ v :: nil).
Proof.
  intros q m L v Hm. pose proof (Zlength_nonneg L) as HL0.
  assert (Hc : (q + m * 4) # UInt |-> v |-- UIntArray.full (q + m * 4) 1 (v :: nil)).
  { unfold UIntArray.full, store_array. simpl. replace (q + m * 4 + 0) with (q + m * 4) by lia. entailer!. }
  sep_apply Hc.
  pose proof (UIntArray.full_merge_to_full q m (m + 1) L (v :: nil) ltac:(lia)) as H.
  rewrite sizeof_uint in H. replace (m + 1 - m) with 1 in H by lia.
  rewrite logic_equiv_sepcon_comm. exact H.
Qed.

Lemma hdr_wr_snoc : forall q m (L : list Z) v, Zlength L = m ->
  hdr_wr q m L ** (q + m * 4) # UInt |-> v |-- hdr_wr q (m + 1) (L ++ v :: nil).
Proof. intros. unfold hdr_wr. apply ui_full_snoc. exact H. Qed.

Lemma sub3 : forall (Bl : list Z) s n, 0 <= s -> 0 <= n -> s + n <= Zlength Bl ->
  sublist 0 s Bl ++ sublist s (s + n) Bl ++ sublist (s + n) (Zlength Bl) Bl = Bl.
Proof.
  intros Bl s n Hs Hn Hl.
  rewrite app_assoc.
  rewrite <- (sublist_split 0 (s + n) s Bl) by lia.
  rewrite <- (sublist_split 0 (Zlength Bl) (s + n) Bl) by lia.
  apply sublist_self. reflexivity.
Qed.

Lemma bias_merge3 : forall p (Bl : list Z) s n, 0 <= s -> 0 <= n -> s + n <= Zlength Bl ->
  bpre p s (sublist 0 s Bl) ** UIntArray.full (p + 4 * s + 0 * 4) n (sublist s (s + n) Bl) **
  bpost (p + 4 * s + n * 4) (Zlength Bl - s - n) (sublist (s + n) (Zlength Bl) Bl)
  |-- UIntArray.full p (Zlength Bl) Bl.
Proof.
  intros p Bl s n Hs Hn Hsn.
  unfold bpre, bpost.
  pose proof (UIntArray.full_merge_to_full p s (s + n) (sublist 0 s Bl) (sublist s (s + n) Bl) ltac:(lia)) as H1.
  rewrite sizeof_uint in H1. replace (s + n - s) with n in H1 by lia.
  replace (p + 4 * s + 0 * 4) with (p + s * 4) by lia.
  sep_apply H1.
  pose proof (UIntArray.full_merge_to_full p (s + n) (Zlength Bl) (sublist 0 s Bl ++ sublist s (s + n) Bl) (sublist (s + n) (Zlength Bl) Bl) ltac:(lia)) as H2.
  rewrite sizeof_uint in H2. replace (Zlength Bl - (s + n)) with (Zlength Bl - s - n) in H2 by lia.
  replace (p + 4 * s + n * 4) with (p + (s + n) * 4) by lia.
  rewrite <- app_assoc in H2. rewrite (sub3 Bl s n ltac:(lia) ltac:(lia) ltac:(lia)) in H2.
  exact H2.
Qed.

Lemma hdr_wr_to_uc : forall q n (W : list Z), Zlength W = n ->
  hdr_wr q n W |-- UCharArray.full q (4 * n) (bytes_of_words W).
Proof. intros. unfold hdr_wr. apply ui_to_uc. exact H. Qed.

(* safe_load_u64: the byte-by-byte OR loop computes the little-endian word *)
Lemma le_word_aux_snoc : forall k (T : list Z) i, 0 <= i ->
  le_word_aux T i (S k) = le_word_aux T i k + 256 ^ Z.of_nat k * (Znth (i + Z.of_nat k) T 0 mod 256).
Proof.
  induction k as [ | k IH ]; intros T i Hi.
  - cbn [le_word_aux]. replace (i + Z.of_nat 0) with i by lia. simpl Z.of_nat. rewrite Z.pow_0_r. lia.
  - replace (le_word_aux T i (S (S k))) with (Znth i T 0 mod 256 + 256 * le_word_aux T (i + 1) (S k)) by reflexivity.
    replace (le_word_aux T i (S k)) with (Znth i T 0 mod 256 + 256 * le_word_aux T (i + 1) k) by reflexivity.
    rewrite (IH T (i + 1) ltac:(lia)).
    rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia.
    replace (i + 1 + Z.of_nat k) with (i + Z.succ (Z.of_nat k)) by lia.
    ring.
Qed.

Lemma le_word_snoc : forall (T : list Z) k, 0 <= k ->
  le_word T 0 (k + 1) = le_word T 0 k + 256 ^ k * (Znth k T 0 mod 256).
Proof.
  intros T k Hk. unfold le_word.
  replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
  rewrite le_word_aux_snoc by lia.
  rewrite Z2Nat.id by lia. replace (0 + k) with k by lia. reflexivity.
Qed.

Lemma land_ones_shiftl : forall m x, 0 <= m -> Z.land (Z.ones m) (Z.shiftl x m) = 0.
Proof.
  intros m x Hm. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.testbit_0_l.
  destruct (Z_lt_ge_dec n m) as [Hlt | Hge].
  - rewrite Z.shiftl_spec_low by lia. rewrite Bool.andb_false_r. reflexivity.
  - rewrite Z.ones_spec_high by lia. reflexivity.
Qed.

Lemma lor_low_high : forall a x m, 0 <= m -> 0 <= a < 2 ^ m ->
  Z.lor a (Z.shiftl x m) = a + 2 ^ m * x.
Proof.
  intros a x m Hm Ha.
  assert (Hland : Z.land a (Z.shiftl x m) = 0).
  { assert (Ha' : Z.land a (Z.ones m) = a) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
    apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.testbit_0_l.
    destruct (Z_lt_ge_dec n m) as [Hlt | Hge].
    - rewrite Z.shiftl_spec_low by lia. apply Bool.andb_false_r.
    - assert (Hbit : Z.testbit a n = false).
      { rewrite <- Ha' at 1. rewrite Z.land_spec. rewrite Z.ones_spec_high by lia. apply Bool.andb_false_r. }
      rewrite Hbit. reflexivity. }
  rewrite <- Z.lxor_lor by exact Hland. rewrite <- Z.add_nocarry_lxor by exact Hland.
  rewrite Z.shiftl_mul_pow2 by lia. ring.
Qed.

Lemma lor_step : forall (T : list Z) i, 0 <= i -> i <= 7 -> 0 <= Znth i T 0 < 256 ->
  Z.lor (le_word T 0 i) (unsigned_last_nbits (Z.shiftl (Znth i T 0) (i * 8)) 64) = le_word T 0 (i + 1).
Proof.
  intros T i Hi Hi7 Hx.
  rewrite le_word_snoc by lia.
  pose proof (le_word_range T 0 i ltac:(lia)) as Hr.
  assert (Hp : 256 ^ i = 2 ^ (i * 8)).
  { replace 256 with (2 ^ 8) by reflexivity. rewrite <- Z.pow_mul_r by lia. rewrite Z.mul_comm. reflexivity. }
  unfold unsigned_last_nbits.
  assert (Hb : Z.shiftl (Znth i T 0) (i * 8) mod 2 ^ 64 = Z.shiftl (Znth i T 0) (i * 8)).
  { rewrite Z.shiftl_mul_pow2 by lia. apply Z.mod_small. rewrite <- Hp.
    split.
    - apply Z.mul_nonneg_nonneg; [ lia | apply Z.pow_nonneg; lia ].
    - assert (256 ^ i <= 256 ^ 7) by (apply Z.pow_le_mono_r; lia).
      assert (Hq : 256 ^ 7 * 256 = 2 ^ 64) by reflexivity.
      nia. }
  rewrite Hb. rewrite lor_low_high by (try lia; rewrite <- Hp; lia).
  rewrite Z.mod_small by lia. rewrite Hp. ring.
Qed.

(* safe_load_u64: the byte window of the array and its little-endian word *)
Lemma uc_split3 : forall b m (T : list Z) ii n, 0 <= ii -> 0 <= n -> ii + n <= m ->
  UCharArray.full b m T |--
  out_pfx b ii (sublist 0 ii T) ** UCharArray.full (b + ii * 1) n (sublist ii (ii + n) T) **
  out_rest (b + (ii + n) * 1) (m - ii - n) (sublist (ii + n) m T).
Proof.
  intros b m T ii n Hi Hn Hm.
  unfold out_pfx, out_rest.
  pose proof (UCharArray.full_split_to_full b ii m T ltac:(lia)) as H1.
  rewrite sizeof_uchar in H1.
  sep_apply H1.
  pose proof (UCharArray.full_split_to_full (b + ii * 1) n (m - ii) (sublist ii m T) ltac:(lia)) as H2.
  rewrite sizeof_uchar in H2.
  sep_apply H2.
  rewrite (Zsublist_Zsublist n m 0 ii T) by lia.
  rewrite (Zsublist_Zsublist (m - ii) m n ii T) by lia.
  replace (0 + ii) with ii by lia. replace (n + ii) with (ii + n) by lia. replace (m - ii + ii) with m by lia.
  replace (b + ii * 1 + n * 1) with (b + (ii + n) * 1) by lia.
  replace (m - ii - n) with (m - ii - n) by lia.
  entailer!.
Qed.

Lemma uc_merge3 : forall b m (T : list Z) ii n, 0 <= ii -> 0 <= n -> ii + n <= m -> Zlength T = m ->
  out_pfx b ii (sublist 0 ii T) ** UCharArray.full (b + ii * 1) n (sublist ii (ii + n) T) **
  out_rest (b + (ii + n) * 1) (m - ii - n) (sublist (ii + n) m T) |-- UCharArray.full b m T.
Proof.
  intros b m T ii n Hi Hn Hm HT.
  unfold out_pfx, out_rest.
  pose proof (UCharArray.full_merge_to_full b ii (ii + n) (sublist 0 ii T) (sublist ii (ii + n) T) ltac:(lia)) as H1.
  rewrite sizeof_uchar in H1. replace (ii + n - ii) with n in H1 by lia.
  sep_apply H1.
  pose proof (UCharArray.full_merge_to_full b (ii + n) m (sublist 0 ii T ++ sublist ii (ii + n) T) (sublist (ii + n) m T) ltac:(lia)) as H2.
  rewrite sizeof_uchar in H2. replace (m - (ii + n)) with (m - ii - n) in H2 by lia.
  rewrite <- app_assoc in H2.
  rewrite <- (sublist_split ii m (ii + n) T) in H2 by lia.
  rewrite <- (sublist_split 0 m ii T) in H2 by lia.
  rewrite (sublist_self T m ltac:(lia)) in H2.
  exact H2.
Qed.

Lemma le_word_aux_sub : forall k (T : list Z) a n i, 0 <= a -> 0 <= i -> i + Z.of_nat k <= n ->
  le_word_aux (sublist a (a + n) T) i k = le_word_aux T (a + i) k.
Proof.
  induction k as [ | k IH ]; intros T a n i Ha Hi Hk.
  - reflexivity.
  - replace (le_word_aux (sublist a (a + n) T) i (S k)) with (Znth i (sublist a (a + n) T) 0 mod 256 + 256 * le_word_aux (sublist a (a + n) T) (i + 1) k) by reflexivity.
    replace (le_word_aux T (a + i) (S k)) with (Znth (a + i) T 0 mod 256 + 256 * le_word_aux T (a + i + 1) k) by reflexivity.
    rewrite Znth_sublist by lia.
    rewrite (IH T a n (i + 1) Ha ltac:(lia) ltac:(rewrite Nat2Z.inj_succ in Hk; lia)).
    replace (i + a) with (a + i) by lia. replace (a + (i + 1)) with (a + i + 1) by lia. reflexivity.
Qed.

Lemma le_word_sub : forall (T : list Z) a n k, 0 <= a -> 0 <= k -> k <= n ->
  le_word (sublist a (a + n) T) 0 k = le_word T a k.
Proof.
  intros T a n k Ha Hk Hkn. unfold le_word.
  rewrite (le_word_aux_sub (Z.to_nat k) T a n 0 Ha ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia)).
  replace (a + 0) with a by lia. reflexivity.
Qed.
