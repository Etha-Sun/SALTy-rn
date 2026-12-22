(* HvxLib.HvxMem -- element encodings of the HVX memory contracts: a vector load/store through a `float *` or `int *`
   (HVX_UVector / HVX_Vector dereference) is the little-endian byte image of 32 elements.  Definitions and lemmas only. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From compcert.lib Require Import Integers.
From SimpleC.SL Require Import FloatLib.
From HvxLib Require Import HvxModel.
Import ListNotations.
Local Open Scope Z_scope.

Definition bits32 (x : fp32) : Z := bits_of_fp32 x.
Definition of32 (z : Z) : fp32 := fp32_of_bits z.
Definition s32 (z : Z) : Z := if z <? 2147483648 then z else z - M32.

Lemma bits32_range : forall x, 0 <= bits32 x < M32.
Proof.
  intros x. pose proof (bits_of_float_value_range x (bits_of_fp32 x) eq_refl) as H.
  unfold bits32, M32. unfold Int.max_unsigned in H. simpl in H. lia.
Qed.

Lemma of32_bits32 : forall x, of32 (bits32 x) = x.
Proof.
  intros x. unfold of32, bits32, fp32_of_bits, bits_of_fp32, Bits.b32_of_bits, Bits.bits_of_b32.
  exact (Bits.binary_float_of_bits_of_binary_float 23 8 _ _ _ x).
Qed.

Lemma bits32_of32 : forall z, 0 <= z < M32 -> bits32 (of32 z) = z.
Proof.
  intros z Hz. unfold of32, bits32, fp32_of_bits, bits_of_fp32, Bits.b32_of_bits, Bits.bits_of_b32.
  apply (Bits.bits_of_binary_float_of_bits 23 8 _ _ _ z). unfold M32 in Hz. simpl. lia.
Qed.

(* float elements: 32 floats of the array L starting at element idx, as the 128-byte register image *)
Definition hvx_load_f32 (L : list fp32) (idx : Z) : list Z :=
  bytes_of_words 32 (hgen 32 (fun j => bits32 (Znth (idx + j) L (of32 0)))).
(* the 32 floats written by a 128-byte store *)
Definition hvx_store_f32 (V : list Z) : list fp32 := hgen 32 (fun j => of32 (hvx_word V j)).

(* int elements (signed 32-bit, as QCP IntArray): 32 ints starting at element idx *)
Definition hvx_load_i32 (L : list Z) (idx : Z) : list Z :=
  bytes_of_words 32 (hgen 32 (fun j => Znth (idx + j) L 0 mod M32)).
Definition hvx_store_i32 (V : list Z) : list Z := hgen 32 (fun j => s32 (hvx_word V j)).

(* the byte image of a list of floats / ints (4 bytes per element, little endian) *)
Definition bytes_of_f32 (L : list fp32) : list Z := bytes_of_words (Zlength L) (map bits32 L).
Definition bytes_of_i32 (L : list Z) : list Z := bytes_of_words (Zlength L) (map (fun z => z mod M32) L).

Lemma Zlength_hvx_load_f32 : forall L idx, Zlength (hvx_load_f32 L idx) = 128.
Proof. intros. unfold hvx_load_f32. rewrite Zlength_bytes_of_words by lia. reflexivity. Qed.
Lemma Zlength_hvx_load_i32 : forall L idx, Zlength (hvx_load_i32 L idx) = 128.
Proof. intros. unfold hvx_load_i32. rewrite Zlength_bytes_of_words by lia. reflexivity. Qed.
Lemma Zlength_hvx_store_f32 : forall V, Zlength (hvx_store_f32 V) = 32.
Proof. intros. unfold hvx_store_f32. apply Zlength_hgen. lia. Qed.
Lemma Zlength_hvx_store_i32 : forall V, Zlength (hvx_store_i32 V) = 32.
Proof. intros. unfold hvx_store_i32. apply Zlength_hgen. lia. Qed.

Lemma is_bvec_hvx_load_f32 : forall L idx, is_bvec 128 (hvx_load_f32 L idx).
Proof. intros. unfold hvx_load_f32. replace 128 with (4 * 32) by lia. apply is_bvec_bytes_of_words. lia. Qed.
Lemma is_bvec_hvx_load_i32 : forall L idx, is_bvec 128 (hvx_load_i32 L idx).
Proof. intros. unfold hvx_load_i32. replace 128 with (4 * 32) by lia. apply is_bvec_bytes_of_words. lia. Qed.

Lemma words_in_range_hgen : forall f, (forall j, 0 <= j < 32 -> 0 <= f j < M32) -> words_in_range (hgen 32 f).
Proof.
  intros f H. split. apply Zlength_hgen. lia.
  intros j Hj. rewrite Znth_hgen by lia. apply H. lia.
Qed.

(* the 32-bit word view of a loaded register is the bit patterns of the loaded elements *)
Lemma hvx_words_load_f32 : forall L idx,
  hvx_words (hvx_load_f32 L idx) = hgen 32 (fun j => bits32 (Znth (idx + j) L (of32 0))).
Proof.
  intros. unfold hvx_load_f32. apply words_bytes_words. apply words_in_range_hgen.
  intros. apply bits32_range.
Qed.

Lemma hvx_words_load_i32 : forall L idx,
  hvx_words (hvx_load_i32 L idx) = hgen 32 (fun j => Znth (idx + j) L 0 mod M32).
Proof.
  intros. unfold hvx_load_i32. apply words_bytes_words. apply words_in_range_hgen.
  intros. unfold M32. apply Z.mod_pos_bound. lia.
Qed.

(* generic extensionality for lists over any element type *)
Lemma list_ext_gen : forall {A : Type} (d : A) (l1 l2 : list A), length l1 = length l2 ->
  (forall n, (n < length l1)%nat -> nth n l1 d = nth n l2 d) -> l1 = l2.
Proof. intros. apply (nth_ext l1 l2 d d); assumption. Qed.

(* load then store of floats is the identity on the loaded elements *)
Lemma hvx_store_load_f32 : forall L idx, 0 <= idx -> idx + 32 <= Zlength L ->
  hvx_store_f32 (hvx_load_f32 L idx) = sublist idx (idx + 32) L.
Proof.
  intros L idx H0 H1. unfold hvx_store_f32. apply (list_ext_gen (of32 0)).
  - apply Nat2Z.inj. rewrite <- !Zlength_correct. rewrite Zlength_hgen by lia. rewrite Zlength_sublist by lia. lia.
  - intros n Hn.
    assert (Hl : Zlength (hgen 32 (fun j => of32 (hvx_word (hvx_load_f32 L idx) j))) = 32) by (apply Zlength_hgen; lia).
    assert (Hn32 : (n < 32)%nat) by (rewrite Zlength_correct in Hl; lia).
    assert (Hz : Znth (Z.of_nat n) (hgen 32 (fun j => of32 (hvx_word (hvx_load_f32 L idx) j))) (of32 0)
               = Znth (Z.of_nat n) (sublist idx (idx + 32) L) (of32 0)).
    { rewrite Znth_hgen by lia.
      rewrite Znth_sublist by lia.
      pose proof (hvx_words_load_f32 L idx) as HW.
      pose proof (Znth_hvx_words (hvx_load_f32 L idx) (Z.of_nat n) ltac:(lia)) as HZ.
      rewrite HW in HZ. rewrite Znth_hgen in HZ by lia.
      rewrite <- HZ. rewrite of32_bits32. f_equal. lia. }
    unfold Znth in Hz. rewrite Nat2Z.id in Hz. exact Hz.
Qed.
