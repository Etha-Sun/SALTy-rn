(* Tactics for the entailments of the x8 RVV unit (E = 1; derived from XtLib/XtRvvAuto3.v by x8/mk_x8.py); the variable names that differ between VCs (g, g_2, ...) are passed as arguments. *)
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
Ltac vc_pf3H BH BW OS IS g bh vl :=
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
Ltac vc_ulrw3H PI PO OS IS BH g bh :=
  try (rewrite (xt_ul_small (PI + 4 * g) ltac:(split; lia)) in *);
  try (rewrite (xt_ul_small (PO + 4 * g * OS) ltac:(split; lia)) in *);
  try (rewrite (xt_ul_small (PO + (4 * g + 1) * OS) ltac:(split; lia)) in *);
  try (rewrite (xt_ul_small (PO + (4 * g + 2) * OS) ltac:(split; lia)) in *);
  try (rewrite (xt_ul_small (PO + (4 * g + 3) * OS) ltac:(split; lia)) in *);
  try (rewrite (xt_ul_small (PI + 4 * g + (BH - bh) * IS) ltac:(split; lia)) in *).


Ltac vc_ulall := repeat match goal with H : context [unsigned_last_nbits ?e 64] |- _ => rewrite (xt_ul_small e ltac:(split; lia)) in H end.
