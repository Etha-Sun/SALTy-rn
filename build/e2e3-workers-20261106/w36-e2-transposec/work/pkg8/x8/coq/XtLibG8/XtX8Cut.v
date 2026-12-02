(* Store-cut steps of the x8 unit: after the store of one 16-byte window the heap pieces are joined and carved again at the next window. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvAuto3 XtLib.XtRvvUl XtLib.XtRvvAuto2.
From XtLibG8 Require Import XtX8Auto.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

(* stepped or not: window a is stored, the next window is b (any position in range) *)
Lemma xt8_step : forall P N S a b V o x,
  o = P + a -> 0 <= a -> a + 16 <= N -> 0 <= b -> b + 16 <= N -> Zlength S = N -> Zlength V = 16 -> x = P + b ->
  UCharArray.full o 16 V ** (UCharArray.undef_full (o + 16 * 1) (16 - 16) ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + 16) (N - a - 16) (sublist (a + 16) N S)))
  |-- UCharArray.full P b (sublist 0 b (xt_put S a V)) ** (UCharArray.undef_full x 16 ** UCharArray.full (P + b + 16) (N - b - 16) (sublist (b + 16) N (xt_put S a V))).
Proof.
  intros P N S a b V o x Ho Ha Haa Hb Hbb HS HV Hx.
  assert (Hl : Zlength (xt_put S a V) = N) by (rewrite Zlength_xt_put; assumption).
  eapply derivable1_trans.
  - replace (16 - 16) with 0 by lia. rewrite UCharArray.undef_full_empty.
    eapply derivable1_trans; [ | apply (xt_join3b P N S a 16 V o Ho Ha ltac:(lia) Haa HS HV) ].
    entailer!.
  - subst x. apply (xt_split3r P N (xt_put S a V) b 16 Hb ltac:(lia) Hbb Hl).
Qed.

(* drop the wrap of the goal's own terms where the argument is in range (hypotheses are left alone) *)
Ltac vc_ulg := repeat match goal with |- context [unsigned_last_nbits ?e 64] => rewrite (xt_ul_small e ltac:(split; lia)) end.

(* the last window of the strip: join only *)
Lemma xt8_join : forall P N S a V o,
  o = P + a -> 0 <= a -> a + 16 <= N -> Zlength S = N -> Zlength V = 16 ->
  UCharArray.full o 16 V ** (UCharArray.undef_full (o + 16 * 1) (16 - 16) ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + 16) (N - a - 16) (sublist (a + 16) N S)))
  |-- UCharArray.full P N (xt_put S a V).
Proof.
  intros P N S a V o Ho Ha Haa HS HV.
  replace (16 - 16) with 0 by lia. rewrite UCharArray.undef_full_empty.
  eapply derivable1_trans; [ | apply (xt_join3b P N S a 16 V o Ho Ha ltac:(lia) Haa HS HV) ].
  entailer!.
Qed.

(* the same with the input window between the heap pieces (as in the loop back-edge) *)
Lemma xt8_joinF : forall P N S a V o PI NIN IN,
  o = P + a -> 0 <= a -> a + 16 <= N -> Zlength S = N -> Zlength V = 16 ->
  UCharArray.full o 16 V ** (UCharArray.undef_full (o + 16 * 1) (16 - 16) ** (UCharArray.full PI NIN IN ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + 16) (N - a - 16) (sublist (a + 16) N S))))
  |-- UCharArray.full PI NIN IN ** UCharArray.full P N (xt_put S a V).
Proof.
  intros P N S a V o PI NIN IN Ho Ha Haa HS HV.
  eapply derivable1_trans.
  - assert (H1 : UCharArray.full o 16 V ** (UCharArray.undef_full (o + 16 * 1) (16 - 16) ** (UCharArray.full PI NIN IN ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + 16) (N - a - 16) (sublist (a + 16) N S))))
        |-- UCharArray.full PI NIN IN ** (UCharArray.full o 16 V ** (UCharArray.undef_full (o + 16 * 1) (16 - 16) ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + 16) (N - a - 16) (sublist (a + 16) N S)))) ) by entailer!.
    exact H1.
  - apply derivable1_sepcon_mono; [ apply derivable1_refl | exact (xt8_join P N S a V o Ho Ha Haa HS HV) ].
Qed.

Lemma xt_rem16_step : forall a, 0 <= a -> Z.rem a 16 = 0 -> Z.rem (a + 16) 16 = 0.
Proof.
  intros a Ha H. rewrite Z.rem_mod_nonneg in * by lia.
  replace (a + 16) with (a + 1 * 16) by lia. rewrite Z.mod_add by lia. exact H.
Qed.

(* the same with the array after the store given by name (S' = xt_put S a V) *)
Lemma xt8_stepS : forall P N S S' a b V o x,
  S' = xt_put S a V -> o = P + a -> 0 <= a -> a + 16 <= N -> 0 <= b -> b + 16 <= N -> Zlength S = N -> Zlength V = 16 -> x = P + b ->
  UCharArray.full o 16 V ** (UCharArray.undef_full (o + 16 * 1) (16 - 16) ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + 16) (N - a - 16) (sublist (a + 16) N S)))
  |-- UCharArray.full P b (sublist 0 b S') ** (UCharArray.undef_full x 16 ** UCharArray.full (P + b + 16) (N - b - 16) (sublist (b + 16) N S')).
Proof. intros. subst S'. apply xt8_step; assumption. Qed.

Lemma xt8_joinS : forall P N S S' a V o,
  S' = xt_put S a V -> o = P + a -> 0 <= a -> a + 16 <= N -> Zlength S = N -> Zlength V = 16 ->
  UCharArray.full o 16 V ** (UCharArray.undef_full (o + 16 * 1) (16 - 16) ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + 16) (N - a - 16) (sublist (a + 16) N S)))
  |-- UCharArray.full P N S'.
Proof. intros. subst S'. apply xt8_join; assumption. Qed.

Lemma xt8_carve : forall P N S a o, o = P + a -> 0 <= a -> a + 16 <= N -> Zlength S = N ->
  UCharArray.full P N S |--
    UCharArray.full P a (sublist 0 a S) ** (UCharArray.undef_full o 16 ** UCharArray.full (P + a + 16) (N - a - 16) (sublist (a + 16) N S)).
Proof. intros. subst o. apply (xt_split3r P N S a 16); [ assumption | lia | assumption | assumption ]. Qed.
