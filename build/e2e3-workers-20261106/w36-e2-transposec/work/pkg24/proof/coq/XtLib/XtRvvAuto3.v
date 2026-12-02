(* Tactics for the entailments of the x16 RVV unit; the variable names that differ between VCs (g, g_2, ...) are passed as arguments. *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvStride XtLib.XtRvvMin XtLib.XtOuter XtLib.XtPhase XtLib.XtStrip XtLib.XtRvvUl XtLib.XtRvvAlt XtLib.XtRvvAuto XtLib.XtRvvAuto2.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

(* geometry facts: products with the strides *)
Ltac vc_pf3 BH BW OS IS g bh vl :=
  pose proof (xt_last16_ge 2 BW ltac:(lia) ltac:(lia));
  unfold xt_nout, xt_nin_rows in *;
  try (pose proof (Z.mul_nonneg_nonneg (BH - 1) IS ltac:(lia) ltac:(lia)));
  try (pose proof (Z.mul_nonneg_nonneg (BW - 1) OS ltac:(lia) ltac:(lia)));
  try (pose proof (Z.mul_nonneg_nonneg (BH - bh) IS ltac:(lia) ltac:(lia)));
  try (pose proof (xt_mono_mul (BH - bh) (BH - 1) IS ltac:(lia) ltac:(lia)));
  try (pose proof (Z.mul_nonneg_nonneg (4 * g) OS ltac:(lia) ltac:(lia)));
  try (pose proof (xt_mono_mul (4 * g) (BW - 1) OS ltac:(lia) ltac:(lia)));
  try (pose proof (xt_mono_mul (4 * g + 0) (BW - 1) OS ltac:(lia) ltac:(lia)));
  try (pose proof (xt_mono_mul (4 * g + 1) (BW - 1) OS ltac:(lia) ltac:(lia)));
  try (pose proof (xt_mono_mul (4 * g + 2) (BW - 1) OS ltac:(lia) ltac:(lia)));
  try (pose proof (xt_mono_mul (4 * g + 3) (BW - 1) OS ltac:(lia) ltac:(lia)));
  try (pose proof (xt_mono_mul vl bh IS ltac:(lia) ltac:(lia)));
  try (pose proof (Z.mul_nonneg_nonneg (vl - 1) IS ltac:(lia) ltac:(lia))).

(* the pointer equalities of the invariant: no wrap for the columns that exist *)
Ltac vc_ulrw3 PI PO OS IS BH g bh :=
  try (rewrite (xt_ul_small (PI + 8 * g) ltac:(split; lia)) in *);
  try (rewrite (xt_ul_small (PO + 4 * g * OS) ltac:(split; lia)) in *);
  try (rewrite (xt_ul_small (PO + (4 * g + 1) * OS) ltac:(split; lia)) in *);
  try (rewrite (xt_ul_small (PO + (4 * g + 2) * OS) ltac:(split; lia)) in *);
  try (rewrite (xt_ul_small (PO + (4 * g + 3) * OS) ltac:(split; lia)) in *);
  try (rewrite (xt_ul_small (PI + 8 * g + (BH - bh) * IS) ltac:(split; lia)) in *).

Lemma xt_join3b : forall p n S a m V o, o = p + a -> 0 <= a -> 0 <= m -> a + m <= n -> Zlength S = n -> Zlength V = m ->
  UCharArray.full o m V ** (UCharArray.full p a (sublist 0 a S) **
  UCharArray.full (p + a + m) (n - a - m) (sublist (a + m) n S)) |--
  UCharArray.full p n (xt_put S a V).
Proof.
  intros p n S a m V o Ho Ha Hm Hamn HS HV. subst o.
  eapply derivable1_trans; [ | apply (xt_join3 p n S a m V Ha Hm Hamn HS HV) ].
  entailer!.
Qed.

Lemma xt_split3r : forall p n S a m, 0 <= a -> 0 <= m -> a + m <= n -> Zlength S = n ->
  UCharArray.full p n S |--
    UCharArray.full p a (sublist 0 a S) ** (UCharArray.undef_full (p + a) m **
    UCharArray.full (p + a + m) (n - a - m) (sublist (a + m) n S)).
Proof.
  intros. sep_apply (xt_split3 p n S a m); try assumption. entailer!.
Qed.
