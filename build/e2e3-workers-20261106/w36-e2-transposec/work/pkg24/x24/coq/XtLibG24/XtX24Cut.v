(* Store-cut steps of the x24 unit with windows of different widths: after the store of a window of wa bytes the heap pieces are joined and
   carved again at the next window (wb bytes; wb = 1 gives the scalar cell of the one-byte store). *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvAuto3 XtLib.XtRvvUl XtLib.XtRvvAuto2.
From XtLibG8 Require Import XtX8Auto XtX8Cut XtX8Cl XtX8To.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma xt24_step : forall wa wb P N S S' a b V o x,
  S' = xt_put S a V -> o = P + a -> 0 <= wa -> 0 <= wb -> 0 <= a -> a + wa <= N -> 0 <= b -> b + wb <= N -> Zlength S = N -> Zlength V = wa -> x = P + b ->
  UCharArray.full o wa V ** (UCharArray.undef_full (o + wa * 1) (wa - wa) ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + wa) (N - a - wa) (sublist (a + wa) N S)))
  |-- UCharArray.full P b (sublist 0 b S') ** (UCharArray.undef_full x wb ** UCharArray.full (P + b + wb) (N - b - wb) (sublist (b + wb) N S')).
Proof.
  intros wa wb P N S S' a b V o x Hs Ho Hwa Hwb Ha Haa Hb Hbb HS HV Hx. subst S'.
  assert (Hl : Zlength (xt_put S a V) = N) by (rewrite Zlength_xt_put; assumption).
  eapply derivable1_trans.
  - apply (xt8_joinL wa P N S a V o Ho Ha Hwa Haa HS HV).
  - subst x. apply (xt_split3r P N (xt_put S a V) b wb Hb Hwb Hbb Hl).
Qed.

Lemma xt24_join : forall wa P N S S' a V o,
  S' = xt_put S a V -> o = P + a -> 0 <= wa -> 0 <= a -> a + wa <= N -> Zlength S = N -> Zlength V = wa ->
  UCharArray.full o wa V ** (UCharArray.undef_full (o + wa * 1) (wa - wa) ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + wa) (N - a - wa) (sublist (a + wa) N S)))
  |-- UCharArray.full P N S'.
Proof. intros. exact (xt8_joinSL wa P N S S' a V o H H0 H1 H2 H3 H4 H5). Qed.

(* a window store followed by the one-byte cell (scalar) *)
Lemma xt24_step_to1 : forall wa P N S S' a b V o x,
  S' = xt_put S a V -> o = P + a -> 0 <= wa -> 0 <= a -> a + wa <= N -> 0 <= b -> b + 1 <= N -> Zlength S = N -> Zlength V = wa -> x = P + b ->
  UCharArray.full o wa V ** (UCharArray.undef_full (o + wa * 1) (wa - wa) ** (UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a + wa) (N - a - wa) (sublist (a + wa) N S)))
  |-- UCharArray.full P b (sublist 0 b S') ** (x # UChar |->_ ** UCharArray.full (P + b + 1) (N - b - 1) (sublist (b + 1) N S')).
Proof.
  intros wa P N S S' a b V o x Hs Ho Hwa Ha Haa Hb Hbb HS HV Hx.
  eapply derivable1_trans; [ apply (xt24_step wa 1 P N S S' a b V o x Hs Ho Hwa ltac:(lia) Ha Haa Hb Hbb HS HV Hx) | ].
  sep_apply (proj1 (xt_ucell1 x)). entailer!.
Qed.

Lemma xt24_part_eq : forall P N E W IN OLD bw bh is os jm ir ir2, ir = ir2 ->
  UCharArray.full P N (xt_part E W IN OLD bw bh is os jm ir) |-- UCharArray.full P N (xt_part E W IN OLD bw bh is os jm ir2).
Proof. intros. subst. apply derivable1_refl. Qed.
