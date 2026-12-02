(* v1.7.0 facts about the partially initialised window relation (appended verbatim by tools/gen_lib.py) *)
Lemma byte_pk4_all : forall a b c d,
  byte (pk4 a b c d) 0 = a mod 256 /\ byte (pk4 a b c d) 1 = b mod 256 /\
  byte (pk4 a b c d) 2 = c mod 256 /\ byte (pk4 a b c d) 3 = d mod 256.
Proof.
  intros a b c d. unfold byte, pk4.
  change (256 ^ 0) with 1. change (256 ^ 1) with 256. change (256 ^ 2) with 65536. change (256 ^ 3) with 16777216.
  assert (Ha : 0 <= a mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (Hb : 0 <= b mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (Hc : 0 <= c mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  assert (Hd : 0 <= d mod 256 < 256) by (apply Z.mod_pos_bound; lia).
  generalize (a mod 256) (b mod 256) (c mod 256) (d mod 256) Ha Hb Hc Hd. clear a b c d Ha Hb Hc Hd.
  intros a b c d Ha Hb Hc Hd.
  repeat split.
  - rewrite Z.div_1_r. symmetry. apply Z.mod_unique_pos with (q := b + 256 * c + 65536 * d); lia.
  - assert (E : (a + 256 * b + 65536 * c + 16777216 * d) / 256 = b + 256 * c + 65536 * d) by (symmetry; apply Z.div_unique_pos with (r := a); lia).
    rewrite E. symmetry. apply Z.mod_unique_pos with (q := c + 256 * d); lia.
  - assert (E : (a + 256 * b + 65536 * c + 16777216 * d) / 65536 = c + 256 * d) by (symmetry; apply Z.div_unique_pos with (r := a + 256 * b); lia).
    rewrite E. symmetry. apply Z.mod_unique_pos with (q := d); lia.
  - assert (E : (a + 256 * b + 65536 * c + 16777216 * d) / 16777216 = d) by (symmetry; apply Z.div_unique_pos with (r := a + 256 * b + 65536 * c); lia).
    rewrite E. apply Z.mod_small; lia.
Qed.

Lemma pk4_bytes : forall w, 0 <= w < M32 -> pk4 (byte w 0) (byte w 1) (byte w 2) (byte w 3) = w.
Proof.
  intros w Hw. unfold M32 in Hw. unfold pk4, byte.
  change (256 ^ 0) with 1. change (256 ^ 1) with 256. change (256 ^ 2) with 65536. change (256 ^ 3) with 16777216.
  rewrite Z.div_1_r.
  assert (E0 : forall x, 0 <= x -> x mod 256 mod 256 = x mod 256) by (intros; apply Z.mod_mod; lia).
  rewrite !E0 by (try apply Z.div_pos; lia).
  assert (D1 : (w / 256) / 256 = w / 65536) by (rewrite Z.div_div by lia; reflexivity).
  assert (D2 : (w / 65536) / 256 = w / 16777216) by (rewrite Z.div_div by lia; reflexivity).
  assert (M0 : w mod 256 = w - 256 * (w / 256)) by (apply Z.mod_eq; lia).
  assert (M1 : (w / 256) mod 256 = w / 256 - 256 * (w / 65536)) by (rewrite Z.mod_eq by lia; rewrite D1; reflexivity).
  assert (M2 : (w / 65536) mod 256 = w / 65536 - 256 * (w / 16777216)) by (rewrite Z.mod_eq by lia; rewrite D2; reflexivity).
  assert (M3 : (w / 16777216) mod 256 = w / 16777216).
  { apply Z.mod_small. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  rewrite M0, M1, M2, M3. lia.
Qed.

Lemma Znth_some_all : forall (T : list Z) k, 0 <= k < Zlength T -> Znth k (some_all T) None = Some (Znth k T 0).
Proof.
  intros T k Hk. unfold some_all, Znth.
  rewrite Zlength_correct in Hk.
  assert (Hl : (Z.to_nat k < length (map (@Some Z) T))%nat) by (rewrite length_map; lia).
  rewrite (nth_indep _ None (Some 0) Hl).
  rewrite (map_nth (@Some Z) T 0 (Z.to_nat k)). reflexivity.
Qed.

Lemma x86_mm_loadu_si128_mix_rel_some_all : forall T i R, 0 <= i -> i + 16 <= Zlength T ->
  (x86_mm_loadu_si128_mix_rel i (some_all T) R <-> R = x86_mm_loadu_si128_b T i).
Proof.
  intros T i R Hi HT. unfold x86_mm_loadu_si128_mix_rel, x86_mixb_ok. split.
  - intros [HR H]. apply (list_ext_Z R _ 4); [exact HR | unfold x86_mm_loadu_si128_b; apply Zlength_agen; lia |].
    intros j Hj. unfold x86_mm_loadu_si128_b. rewrite Znth_agen by lia. unfold x86_word_b.
    assert (Hb : forall t, 0 <= t < 4 -> byte (Znth j R 0) t = Znth (i + 4 * j + t) T 0 mod 256).
    { intros t Ht. destruct (H j t ltac:(lia) ltac:(lia)) as [_ H2]. rewrite Znth_some_all in H2 by lia. exact H2. }
    destruct (H j 0 ltac:(lia) ltac:(lia)) as [Hr _].
    rewrite <- (pk4_bytes (Znth j R 0) Hr).
    pose proof (Hb 0 ltac:(lia)) as B0. pose proof (Hb 1 ltac:(lia)) as B1. pose proof (Hb 2 ltac:(lia)) as B2. pose proof (Hb 3 ltac:(lia)) as B3.
    rewrite B0, B1, B2, B3.
    unfold pk4. rewrite !Z.mod_mod by lia.
    replace (i + 4 * j + 0) with (i + 4 * j) by lia.
    replace (i + 4 * j + 1) with (i + 4 * j + 1) by lia.
    replace (i + 4 * (j)) with (i + 4 * j) by lia.
    assert (E1 : i + 4 * j + 1 = i + 4 * j + 1) by lia.
    reflexivity.
  - intros ->. split; [unfold x86_mm_loadu_si128_b; apply Zlength_agen; lia |].
    intros j t Hj Ht. unfold x86_mm_loadu_si128_b. rewrite Znth_agen by lia. unfold x86_word_b.
    split.
    + unfold pk4. repeat (apply Z.add_nonneg_nonneg || apply Z.mul_nonneg_nonneg); try (apply Z.mod_pos_bound; lia); try lia.
      unfold M32.
      assert (A : forall x, 0 <= x mod 256 < 256) by (intros; apply Z.mod_pos_bound; lia).
      pose proof (A (Znth (i + 4 * j) T 0)). pose proof (A (Znth (i + 4 * j + 1) T 0)). pose proof (A (Znth (i + 4 * j + 2) T 0)). pose proof (A (Znth (i + 4 * j + 3) T 0)).
      lia.
    + rewrite Znth_some_all by lia.
      destruct (byte_pk4_all (Znth (i + 4 * j) T 0) (Znth (i + 4 * j + 1) T 0) (Znth (i + 4 * j + 2) T 0) (Znth (i + 4 * j + 3) T 0)) as (B0 & B1 & B2 & B3).
      assert (t = 0 \/ t = 1 \/ t = 2 \/ t = 3) as [-> | [-> | [-> | ->]]] by lia.
      * rewrite B0. replace (i + 4 * j + 0) with (i + 4 * j) by lia. reflexivity.
      * rewrite B1. reflexivity.
      * rewrite B2. reflexivity.
      * rewrite B3. reflexivity.
Qed.
