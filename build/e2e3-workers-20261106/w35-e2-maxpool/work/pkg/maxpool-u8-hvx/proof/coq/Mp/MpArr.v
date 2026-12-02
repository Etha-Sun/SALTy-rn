(* MpArr: heap-shape lemmas (carve / uncarve of the byte arrays, exposing a cell of the pointer table) used by the VCs.
   The three sublist helper lemmas are adapted from the W33 x32-unpool package (UnpoolLemmas.v). *)
From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma sublist_sublist_L : forall (S : list Z) a w N,
  0 <= a -> 0 <= w -> a + w <= N -> N <= Zlength S ->
  sublist w (N - a) (sublist a N S) = sublist (a + w) N S.
Proof.
  intros S a w N Ha Hw HaN HN.
  unfold sublist.
  rewrite (firstn_skipn_comm (Z.to_nat (N - a)) (Z.to_nat a) (firstn (Z.to_nat N) S)).
  replace (Z.to_nat a + Z.to_nat (N - a))%nat with (Z.to_nat N) by lia.
  rewrite firstn_firstn.
  replace (Nat.min (Z.to_nat N) (Z.to_nat N)) with (Z.to_nat N) by lia.
  rewrite skipn_skipn.
  replace (Z.to_nat w + Z.to_nat a)%nat with (Z.to_nat (a + w)) by lia.
  reflexivity.
Qed.

Lemma sublist_sub0_L : forall (S : list Z) a w N,
  0 <= a -> 0 <= w -> a + w <= N -> N <= Zlength S ->
  sublist 0 w (sublist a N S) = sublist a (a + w) S.
Proof.
  intros S a w N Ha Hw HaN HN.
  unfold sublist.
  rewrite skipn_O.
  rewrite (firstn_skipn_comm (Z.to_nat w) (Z.to_nat a) (firstn (Z.to_nat N) S)).
  rewrite firstn_firstn.
  replace (Nat.min (Z.to_nat a + Z.to_nat w) (Z.to_nat N)) with (Z.to_nat a + Z.to_nat w)%nat by lia.
  replace (Z.to_nat (a + w)) with (Z.to_nat a + Z.to_nat w)%nat by lia.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ CharArray (s8 memory) *)
Lemma char_carve_undef : forall y N S a w, 0 <= a -> 0 <= w -> a + w <= N -> Zlength S = N ->
  CharArray.full y N S |--
  CharArray.full y a (sublist 0 a S) **
  CharArray.undef_full (y + a * sizeof_front_end_type FET_char) w **
  CharArray.full (y + (a + w) * sizeof_front_end_type FET_char) (N - a - w) (sublist (a + w) N S).
Proof.
  intros y N S a w Ha Hw HaN HS.
  sep_apply (CharArray.full_split_to_full y a N S (ltac:(lia))).
  sep_apply (CharArray.full_split_to_full (y + a * sizeof_front_end_type FET_char) w (N - a) (sublist a N S) (ltac:(lia))).
  rewrite (sublist_sublist_L S a w N) by lia.
  rewrite (sublist_sub0_L S a w N) by lia.
  sep_apply (CharArray.full_to_undef_full (y + a * sizeof_front_end_type FET_char) w (sublist a (a + w) S)).
  replace (y + a * sizeof_front_end_type FET_char + w * sizeof_front_end_type FET_char)
    with (y + (a + w) * sizeof_front_end_type FET_char) by ring.
  replace (N - a - w) with ((N - a) - w) by lia.
  cancel.
Qed.

Lemma char_carve_full : forall y N S a w, 0 <= a -> 0 <= w -> a + w <= N -> Zlength S = N ->
  CharArray.full y N S |--
  CharArray.full y a (sublist 0 a S) **
  CharArray.full (y + a * sizeof_front_end_type FET_char) w (sublist a (a + w) S) **
  CharArray.full (y + (a + w) * sizeof_front_end_type FET_char) (N - a - w) (sublist (a + w) N S).
Proof.
  intros y N S a w Ha Hw HaN HS.
  sep_apply (CharArray.full_split_to_full y a N S (ltac:(lia))).
  sep_apply (CharArray.full_split_to_full (y + a * sizeof_front_end_type FET_char) w (N - a) (sublist a N S) (ltac:(lia))).
  rewrite (sublist_sublist_L S a w N) by lia.
  rewrite (sublist_sub0_L S a w N) by lia.
  replace (y + a * sizeof_front_end_type FET_char + w * sizeof_front_end_type FET_char)
    with (y + (a + w) * sizeof_front_end_type FET_char) by ring.
  replace (N - a - w) with ((N - a) - w) by lia.
  cancel.
Qed.

Lemma char_uncarve : forall y N P W Q a w, 0 <= a -> 0 <= w -> a + w <= N ->
  CharArray.full y a P **
  CharArray.full (y + a * sizeof_front_end_type FET_char) w W **
  CharArray.full (y + (a + w) * sizeof_front_end_type FET_char) (N - a - w) Q
  |-- CharArray.full y N (P ++ W ++ Q).
Proof.
  intros y N P W Q a w Ha Hw HaN.
  replace (y + (a + w) * sizeof_front_end_type FET_char)
    with (y + a * sizeof_front_end_type FET_char + w * sizeof_front_end_type FET_char) by ring.
  replace (N - a - w) with ((N - a) - w) by lia.
  sep_apply (CharArray.full_merge_to_full (y + a * sizeof_front_end_type FET_char) w (N - a) W Q (ltac:(lia))).
  sep_apply (CharArray.full_merge_to_full y a N P (W ++ Q) (ltac:(lia))).
  cancel.
Qed.

(* ------------------------------------------------------------------ UCharArray (u8 memory): same statements *)
Lemma uchar_carve_undef : forall y N S a w, 0 <= a -> 0 <= w -> a + w <= N -> Zlength S = N ->
  UCharArray.full y N S |--
  UCharArray.full y a (sublist 0 a S) **
  UCharArray.undef_full (y + a * sizeof_front_end_type FET_uchar) w **
  UCharArray.full (y + (a + w) * sizeof_front_end_type FET_uchar) (N - a - w) (sublist (a + w) N S).
Proof.
  intros y N S a w Ha Hw HaN HS.
  sep_apply (UCharArray.full_split_to_full y a N S (ltac:(lia))).
  sep_apply (UCharArray.full_split_to_full (y + a * sizeof_front_end_type FET_uchar) w (N - a) (sublist a N S) (ltac:(lia))).
  rewrite (sublist_sublist_L S a w N) by lia.
  rewrite (sublist_sub0_L S a w N) by lia.
  sep_apply (UCharArray.full_to_undef_full (y + a * sizeof_front_end_type FET_uchar) w (sublist a (a + w) S)).
  replace (y + a * sizeof_front_end_type FET_uchar + w * sizeof_front_end_type FET_uchar)
    with (y + (a + w) * sizeof_front_end_type FET_uchar) by ring.
  replace (N - a - w) with ((N - a) - w) by lia.
  cancel.
Qed.

Lemma uchar_carve_full : forall y N S a w, 0 <= a -> 0 <= w -> a + w <= N -> Zlength S = N ->
  UCharArray.full y N S |--
  UCharArray.full y a (sublist 0 a S) **
  UCharArray.full (y + a * sizeof_front_end_type FET_uchar) w (sublist a (a + w) S) **
  UCharArray.full (y + (a + w) * sizeof_front_end_type FET_uchar) (N - a - w) (sublist (a + w) N S).
Proof.
  intros y N S a w Ha Hw HaN HS.
  sep_apply (UCharArray.full_split_to_full y a N S (ltac:(lia))).
  sep_apply (UCharArray.full_split_to_full (y + a * sizeof_front_end_type FET_uchar) w (N - a) (sublist a N S) (ltac:(lia))).
  rewrite (sublist_sublist_L S a w N) by lia.
  rewrite (sublist_sub0_L S a w N) by lia.
  replace (y + a * sizeof_front_end_type FET_uchar + w * sizeof_front_end_type FET_uchar)
    with (y + (a + w) * sizeof_front_end_type FET_uchar) by ring.
  replace (N - a - w) with ((N - a) - w) by lia.
  cancel.
Qed.

Lemma uchar_uncarve : forall y N P W Q a w, 0 <= a -> 0 <= w -> a + w <= N ->
  UCharArray.full y a P **
  UCharArray.full (y + a * sizeof_front_end_type FET_uchar) w W **
  UCharArray.full (y + (a + w) * sizeof_front_end_type FET_uchar) (N - a - w) Q
  |-- UCharArray.full y N (P ++ W ++ Q).
Proof.
  intros y N P W Q a w Ha Hw HaN.
  replace (y + (a + w) * sizeof_front_end_type FET_uchar)
    with (y + a * sizeof_front_end_type FET_uchar + w * sizeof_front_end_type FET_uchar) by ring.
  replace (N - a - w) with ((N - a) - w) by lia.
  sep_apply (UCharArray.full_merge_to_full (y + a * sizeof_front_end_type FET_uchar) w (N - a) W Q (ltac:(lia))).
  sep_apply (UCharArray.full_merge_to_full y a N P (W ++ Q) (ltac:(lia))).
  cancel.
Qed.
