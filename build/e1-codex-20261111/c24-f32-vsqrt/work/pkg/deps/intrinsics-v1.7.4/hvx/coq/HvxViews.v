(* HvxLib.HvxViews -- lemmas about the 32-bit word view used by the cross-checks (bitwise operations, splat). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From HvxLib Require Import HvxModel.
Import ListNotations.
Local Open Scope Z_scope.

Lemma Znth_map_in : forall {A B : Type} (f : A -> B) (l : list A) j (d : A) (d' : B),
  0 <= j < Zlength l -> Znth j (map f l) d' = f (Znth j l d).
Proof.
  intros A B f l j d d' H. unfold Znth.
  rewrite (nth_indep (map f l) d' (f d)).
  - rewrite map_nth. reflexivity.
  - rewrite length_map. rewrite Zlength_correct in H. lia.
Qed.

Lemma In_Zseq0 : forall n i, In i (Zseq 0 (Z.to_nat n)) -> 0 <= i < n.
Proof.
  intros n i H. destruct (In_nth _ _ 0 H) as [k [Hk Hnk]]. rewrite Zseq_length in Hk.
  rewrite Zseq_nth in Hnk by exact Hk. lia.
Qed.

Lemma hgen_ext_gen : forall {A : Type} n (f g : Z -> A), (forall i, 0 <= i < n -> f i = g i) -> hgen n f = hgen n g.
Proof. intros A n f g H. unfold hgen. apply map_ext_in. intros i Hi. apply H. apply In_Zseq0. exact Hi. Qed.

Lemma Zlength_map_Z : forall {A B : Type} (f : A -> B) (l : list A), Zlength (map f l) = Zlength l.
Proof. intros. rewrite !Zlength_correct, length_map. reflexivity. Qed.

Lemma shiftr_small : forall n a, 0 <= n -> 0 <= a < 2 ^ n -> Z.shiftr a n = 0.
Proof. intros. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. lia. Qed.

Lemma lt_pow2_of_shiftr : forall n a, 0 <= n -> 0 <= a -> Z.shiftr a n = 0 -> a < 2 ^ n.
Proof.
  intros n a Hn Ha Hs. rewrite Z.shiftr_div_pow2 in Hs by lia.
  assert (Hp : 0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  apply Z.div_small_iff in Hs; lia.
Qed.

Lemma land_lt_M32 : forall a b, 0 <= a < M32 -> 0 <= b < M32 -> 0 <= Z.land a b < M32.
Proof.
  intros a b Ha Hb. unfold M32 in *.
  assert (0 <= Z.land a b) by (apply Z.land_nonneg; lia).
  split. lia. change 4294967296 with (2 ^ 32). apply lt_pow2_of_shiftr; [lia|lia|].
  rewrite Z.shiftr_land. rewrite !(shiftr_small 32) by (try lia; change (2 ^ 32) with 4294967296; lia). reflexivity.
Qed.

Lemma lor_lt_M32 : forall a b, 0 <= a < M32 -> 0 <= b < M32 -> 0 <= Z.lor a b < M32.
Proof.
  intros a b Ha Hb. unfold M32 in *.
  assert (0 <= Z.lor a b) by (apply Z.lor_nonneg; lia).
  split. lia. change 4294967296 with (2 ^ 32). apply lt_pow2_of_shiftr; [lia|lia|].
  rewrite Z.shiftr_lor. rewrite !(shiftr_small 32) by (try lia; change (2 ^ 32) with 4294967296; lia). reflexivity.
Qed.

Lemma Znth_bytes_of_words_i : forall n X i, 0 <= i < 4 * n ->
  Znth i (bytes_of_words n X) 0 = u32_byte (Znth (i / 4) X 0) (i mod 4).
Proof. intros. unfold bytes_of_words. rewrite Znth_hgen by lia. reflexivity. Qed.

(* the byte image of a bitwise operation on words is the bytewise operation on the byte images *)
Lemma bytes_of_words_land : forall X Y,
  bytes_of_words 32 (hgen 32 (fun j => Z.land (Znth j X 0) (Znth j Y 0))) =
  hgen 128 (fun i => Z.land (Znth i (bytes_of_words 32 X) 0) (Znth i (bytes_of_words 32 Y) 0)).
Proof.
  intros X Y. unfold bytes_of_words at 1. apply hgen_ext. lia. intros i Hi.
  pose proof (div4_bounds i 32 ltac:(lia)) as D. pose proof (Z.mod_pos_bound i 4 ltac:(lia)) as M.
  rewrite Znth_hgen by lia. rewrite u32_byte_land.
  rewrite !Znth_bytes_of_words_i by lia. reflexivity.
Qed.

Lemma bytes_of_words_lor : forall X Y,
  bytes_of_words 32 (hgen 32 (fun j => Z.lor (Znth j X 0) (Znth j Y 0))) =
  hgen 128 (fun i => Z.lor (Znth i (bytes_of_words 32 X) 0) (Znth i (bytes_of_words 32 Y) 0)).
Proof.
  intros X Y. unfold bytes_of_words at 1. apply hgen_ext. lia. intros i Hi.
  pose proof (div4_bounds i 32 ltac:(lia)) as D. pose proof (Z.mod_pos_bound i 4 ltac:(lia)) as M.
  rewrite Znth_hgen by lia. rewrite u32_byte_lor.
  rewrite !Znth_bytes_of_words_i by lia. reflexivity.
Qed.

(* byte k of x only depends on x mod 2^32 *)
Lemma u32_byte_mod : forall x k, 0 <= k < 4 -> u32_byte (x mod M32) k = u32_byte x k.
Proof.
  intros x k Hk. unfold u32_byte. apply Z.bits_inj'. intros n Hn.
  rewrite !Z.land_spec.
  destruct (Z_lt_ge_dec n 8) as [Hlt | Hge].
  - rewrite !Z.shiftr_spec by lia.
    unfold M32. replace 4294967296 with (2 ^ 32) by reflexivity.
    rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - replace 255 with (Z.ones 8) by reflexivity.
    rewrite (Z.ones_spec_high 8 n) by lia. rewrite !andb_false_r. reflexivity.
Qed.
