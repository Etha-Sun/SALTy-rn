(* Lemmas of the SSE2 unit (the x86 library functions applied to the broadcast word). *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Import ListNotations.
From X86Lib Require Import X86Base X86Lib.
Require Import UnpoolSpec.UnpoolSpec.
Require Import UnpoolSpec.UnpoolLemmas.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma store_words_set1 : forall n fill, 0 <= n <= 4 -> x86_store_words (x86_mm_set1_epi32 fill) n = rep fill n.
Proof.
  intros n fill Hn.
  unfold x86_store_words.
  set (V := x86_mm_set1_epi32 fill).
  assert (HV : forall j, 0 <= j < 4 -> Znth j V 0 = fill mod 4294967296).
  { intros j Hj. unfold V, x86_mm_set1_epi32. rewrite Znth_agen by lia. unfold u32, M32. reflexivity. }
  assert (HL : Zlength (agen n (fun j => Znth j V 0)) = n) by (apply Zlength_agen; lia).
  assert (HLn : length (agen n (fun j => Znth j V 0)) = Z.to_nat n) by (rewrite Zlength_correct in HL; lia).
  unfold rep.
  apply (nth_ext _ _ 0 0).
  - rewrite repeat_length. exact HLn.
  - intros i Hi. rewrite HLn in Hi.
    assert (Hz : Znth (Z.of_nat i) (agen n (fun j => Znth j V 0)) 0 = nth i (agen n (fun j => Znth j V 0)) 0).
    { unfold Znth. rewrite Nat2Z.id. reflexivity. }
    rewrite <- Hz.
    rewrite Znth_agen by lia.
    rewrite HV by lia.
    assert (Hin : In (nth i (repeat (fill mod 4294967296) (Z.to_nat n)) 0) (repeat (fill mod 4294967296) (Z.to_nat n))).
    { apply nth_In. rewrite repeat_length. exact Hi. }
    symmetry. apply (repeat_spec (Z.to_nat n)). exact Hin.
Qed.

(* the int written by the 1-cell tail (cvtsi128_si32 of the broadcast word, stored through an int pointer) is the word *)
Lemma cvt_set1 : forall fill, unsigned_last_nbits (x86_mm_cvtsi128_si32 (x86_mm_set1_epi32 fill)) 32 = fill mod 4294967296.
Proof.
  intros fill.
  unfold x86_mm_cvtsi128_si32, x86_mm_set1_epi32.
  rewrite Znth_agen by lia.
  unfold s32, u32, M32, unsigned_last_nbits.
  change (2 ^ 32) with 4294967296.
  destruct (Z.ltb_spec (fill mod 4294967296) 2147483648) as [H|H].
  - rewrite Z.mod_mod by lia. reflexivity.
  - replace (fill mod 4294967296 - 4294967296) with (fill mod 4294967296 + (-1) * 4294967296) by ring.
    rewrite Z.mod_add by lia.
    rewrite Z.mod_mod by lia. reflexivity.
Qed.

(* the last cell of the window: an undef array of one cell is an undef store *)
Lemma uint_undef_one : forall p, UIntArray.undef_full p 1 |-- p # UInt |->_.
Proof.
  intros p.
  pose proof (UIntArray.undef_full_unfold p 0 ([] : list Z) ltac:(lia)) as H.
  replace (0 + 1) with 1 in H by lia.
  rewrite H.
  rewrite (UIntArray.undef_seg_empty p 1).
  unfold StoreUIntAsElement.undefstoreA.
  replace (p + 0 * sizeof_front_end_type FET_uint) with p by lia.
  entailer!.
Qed.

(* the same cell, seen through the int-pointer cast of the original source (both are 4 undefined bytes) *)
Lemma uint_undef_to_int : forall p, UIntArray.undef_full p 1 |-- p # Int |->_.
Proof.
  intros p.
  sep_apply (uint_undef_one p).
  rewrite (undef_store_uint_undef_store_char p).
  rewrite (undef_store_int_undef_store_char p).
  entailer!.
Qed.

(* the int written by the tail store, read back as an unsigned cell holding the broadcast word *)
Lemma int_cell_word : forall p fill,
  p # Int |-> (x86_mm_cvtsi128_si32 (x86_mm_set1_epi32 fill)) |-- p # UInt |-> (fill mod 4294967296).
Proof.
  intros p fill.
  sep_apply (store_int_cast p (x86_mm_cvtsi128_si32 (x86_mm_set1_epi32 fill))).
  rewrite cvt_set1.
  entailer!.
Qed.

Lemma uint_cell_full : forall q v, q # UInt |-> v |-- UIntArray.full q 1 [v].
Proof.
  intros q v.
  rewrite (UIntArray.full_unfold q 1 ([] : list Z) v).
  rewrite (UIntArray.seg_empty q 1 1).
  unfold StoreUIntAsElement.storeA.
  replace (q + 0 * sizeof_front_end_type FET_uint) with q by lia.
  entailer!.
Qed.

(* d broadcast words followed by one more broadcast word stored as a single cell *)
Lemma uint_merge_cell : forall P d v, 0 <= d ->
  UIntArray.full P d (rep v d) ** (P + d * sizeof_front_end_type FET_uint) # UInt |-> (v mod 4294967296)
  |-- UIntArray.full P (d + 1) (rep v (d + 1)).
Proof.
  intros P d v Hd.
  sep_apply (uint_cell_full (P + d * sizeof_front_end_type FET_uint) (v mod 4294967296)).
  assert (H1 : [v mod 4294967296] = rep v 1) by reflexivity.
  rewrite H1.
  sep_apply (uint_merge_rep P d 1 v ltac:(lia) ltac:(lia)).
  cancel.
Qed.
