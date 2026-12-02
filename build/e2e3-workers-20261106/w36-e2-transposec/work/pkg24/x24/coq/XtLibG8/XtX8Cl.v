(* Window length LL (8, 4, 2, 1) versions of the store-cut lemmas of XtX8Cut.v. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvAuto3 XtLib.XtRvvUl XtLib.XtRvvAuto2.
From XtLibG8 Require Import XtX8Auto XtX8Cut.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma xt8_joinL : forall LL P N S a V o,
  o = P + a -> 0 <= a -> 0 <= LL -> a + LL <= N -> Zlength S = N -> Zlength V = LL ->
  UCharArray.full o LL V ** (UCharArray.undef_full (o + LL * 1) (LL - LL) ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + LL) (N - a - LL) (sublist (a + LL) N S)))
  |-- UCharArray.full P N (xt_put S a V).
Proof.
  intros LL P N S a V o Ho Ha HL Haa HS HV.
  replace (LL - LL) with 0 by lia. rewrite UCharArray.undef_full_empty.
  eapply derivable1_trans; [ | apply (xt_join3b P N S a LL V o Ho Ha HL Haa HS HV) ].
  entailer!.
Qed.

Lemma xt8_stepSL : forall LL P N S S' a b V o x,
  S' = xt_put S a V -> o = P + a -> 0 <= LL -> 0 <= a -> a + LL <= N -> 0 <= b -> b + LL <= N -> Zlength S = N -> Zlength V = LL -> x = P + b ->
  UCharArray.full o LL V ** (UCharArray.undef_full (o + LL * 1) (LL - LL) ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + LL) (N - a - LL) (sublist (a + LL) N S)))
  |-- UCharArray.full P b (sublist 0 b S') ** (UCharArray.undef_full x LL ** UCharArray.full (P + b + LL) (N - b - LL) (sublist (b + LL) N S')).
Proof.
  intros LL P N S S' a b V o x Hs Ho HL Ha Haa Hb Hbb HS HV Hx. subst S'.
  assert (Hl : Zlength (xt_put S a V) = N) by (rewrite Zlength_xt_put; assumption).
  eapply derivable1_trans.
  - apply (xt8_joinL LL P N S a V o Ho Ha HL Haa HS HV).
  - subst x. apply (xt_split3r P N (xt_put S a V) b LL Hb HL Hbb Hl).
Qed.

Lemma xt8_joinSL : forall LL P N S S' a V o,
  S' = xt_put S a V -> o = P + a -> 0 <= LL -> 0 <= a -> a + LL <= N -> Zlength S = N -> Zlength V = LL ->
  UCharArray.full o LL V ** (UCharArray.undef_full (o + LL * 1) (LL - LL) ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + LL) (N - a - LL) (sublist (a + LL) N S)))
  |-- UCharArray.full P N S'.
Proof. intros. subst S'. apply xt8_joinL; assumption. Qed.

Lemma xt8_carveL : forall LL P N S a o, o = P + a -> 0 <= LL -> 0 <= a -> a + LL <= N -> Zlength S = N ->
  UCharArray.full P N S |--
    UCharArray.full P a (sublist 0 a S) ** (UCharArray.undef_full o LL ** UCharArray.full (P + a + LL) (N - a - LL) (sublist (a + LL) N S)).
Proof. intros. subst o. apply (xt_split3r P N S a LL); assumption. Qed.

(* case split on the xt_min terms whose second argument is a variable (rem): terms like xt_min r (bh - 1) are left alone *)
Require Import XtLib.XtRvvMin.
Ltac vc_minr := repeat match goal with
  | H : context [xt_min ?a ?r] |- _ => is_var r; let E := fresh "Hmin" in destruct (xt_min_spec a r) as [[? E] | [? E]]; rewrite E in *; clear E
  | |- context [xt_min ?a ?r] => is_var r; let E := fresh "Hmin" in destruct (xt_min_spec a r) as [[? E] | [? E]]; rewrite E in *; clear E
  end.
