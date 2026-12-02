(* HVX K helper, part 10: little-endian word lemmas and the 3-way split of the safe_load_u64 loop (copied from the x86 package, no x86 dependency). *)
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From CommonLib Require Import CommonLib CommonLibV170.
From PackwRef Require Import PackwRef PackwK PackwLemmas PackwTile PackwHvxB PackwHvxK PackwHvxK2.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope list.
Import Snaive_C_Rules64.
Local Open Scope sac.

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
