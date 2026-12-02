(* Tail of the x8 unit: the one-byte block stores a scalar cell (p # UChar |-> v), not a one-element array. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Import ListNotations.

Lemma xt_cell1 : forall p v, UCharArray.full p 1 [v] --||-- p # UChar |-> v.
Proof.
  intros. unfold UCharArray.full, store_array. simpl.
  unfold StoreUCharAsElement.storeA.
  try (replace (p + 0 * sizeof(UCHAR)) with p by lia).
  try (replace (p + 0) with p by lia).
  split; entailer!.
Qed.

Lemma xt_ucell1 : forall p, UCharArray.undef_full p 1 --||-- p # UChar |->_.
Proof.
  intros. unfold UCharArray.undef_full, store_undef_array. simpl.
  unfold StoreUCharAsElement.undefstoreA.
  try (replace (p + 0 * sizeof(UCHAR)) with p by lia).
  try (replace (p + 0) with p by lia).
  split; entailer!.
Qed.

From XtLibG8 Require Import XtX8Cut XtX8Cl.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE.

Lemma xt1_carve : forall P N S a o, o = P + a -> 0 <= a -> a + 1 <= N -> Zlength S = N ->
  UCharArray.full P N S |-- UCharArray.full P a (sublist 0 a S) ** (o # UChar |->_ ** UCharArray.full (P + a + 1) (N - a - 1) (sublist (a + 1) N S)).
Proof.
  intros P N S a o Ho Ha Haa HS.
  eapply derivable1_trans; [ apply (xt8_carveL 1 P N S a o Ho ltac:(lia) Ha Haa HS) | ].
  sep_apply (proj1 (xt_ucell1 o)). entailer!.
Qed.

Lemma xt1_cellL : forall o v R, o # UChar |-> v ** R |-- UCharArray.full o 1 [v] ** (UCharArray.undef_full (o + 1 * 1) (1 - 1) ** R).
Proof.
  intros. replace (1 - 1) with 0 by lia. rewrite UCharArray.undef_full_empty.
  sep_apply (proj2 (xt_cell1 o v)). entailer!.
Qed.

Lemma xt1_stepS0 : forall P N S S' a b v o x, S' = xt_put S a [v] -> o = P + a -> 0 <= a -> a + 1 <= N -> 0 <= b -> b + 1 <= N -> Zlength S = N -> x = P + b ->
  o # UChar |-> v ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + 1) (N - a - 1) (sublist (a + 1) N S))
  |-- UCharArray.full P b (sublist 0 b S') ** (x # UChar |->_ ** UCharArray.full (P + b + 1) (N - b - 1) (sublist (b + 1) N S')).
Proof.
  intros P N S S' a b v o x Hs Ho Ha Haa Hb Hbb HS Hx.
  eapply derivable1_trans; [ apply xt1_cellL | ].
  eapply derivable1_trans; [ apply (xt8_stepSL 1 P N S S' a b [v] o x Hs Ho ltac:(lia) Ha Haa Hb Hbb HS ltac:(reflexivity) Hx) | ].
  sep_apply (proj1 (xt_ucell1 x)). entailer!.
Qed.

Lemma xt1_joinS0 : forall P N S S' a v o, S' = xt_put S a [v] -> o = P + a -> 0 <= a -> a + 1 <= N -> Zlength S = N ->
  o # UChar |-> v ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + 1) (N - a - 1) (sublist (a + 1) N S))
  |-- UCharArray.full P N S'.
Proof.
  intros P N S S' a v o Hs Ho Ha Haa HS.
  eapply derivable1_trans; [ apply xt1_cellL | ].
  apply (xt8_joinSL 1 P N S S' a [v] o Hs Ho ltac:(lia) Ha Haa HS ltac:(reflexivity)).
Qed.

Lemma xt1_reord : forall (A B C : Assertion), A ** (B ** C) |-- B ** (A ** C).
Proof. intros. entailer!. Qed.

Lemma xt1_stepS : forall P N S S' a b v o x, S' = xt_put S a [v] -> o = P + a -> 0 <= a -> a + 1 <= N -> 0 <= b -> b + 1 <= N -> Zlength S = N -> x = P + b ->
  UCharArray.full P a (sublist 0 a S) ** (o # UChar |-> v ** UCharArray.full (P + a + 1) (N - a - 1) (sublist (a + 1) N S))
  |-- UCharArray.full P b (sublist 0 b S') ** (x # UChar |->_ ** UCharArray.full (P + b + 1) (N - b - 1) (sublist (b + 1) N S')).
Proof.
  intros P N S S' a b v o x Hs Ho Ha Haa Hb Hbb HS Hx.
  eapply derivable1_trans; [ apply xt1_reord | ].
  apply (xt1_stepS0 P N S S' a b v o x Hs Ho Ha Haa Hb Hbb HS Hx).
Qed.

Lemma xt1_joinS : forall P N S S' a v o, S' = xt_put S a [v] -> o = P + a -> 0 <= a -> a + 1 <= N -> Zlength S = N ->
  UCharArray.full P a (sublist 0 a S) ** (o # UChar |-> v ** UCharArray.full (P + a + 1) (N - a - 1) (sublist (a + 1) N S))
  |-- UCharArray.full P N S'.
Proof.
  intros P N S S' a v o Hs Ho Ha Haa HS.
  eapply derivable1_trans; [ apply xt1_reord | ].
  apply (xt1_joinS0 P N S S' a v o Hs Ho Ha Haa HS).
Qed.
