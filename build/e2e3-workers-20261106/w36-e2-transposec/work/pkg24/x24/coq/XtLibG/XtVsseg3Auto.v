(* Proof-search helpers for the verification conditions of the x24 RVV unit (E = 3, one column per pass). *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import XtLib.XtBaseE XtLib.XtDefs XtLib.XtLemmas XtLib.XtMemE XtLib.XtRvvStride XtLib.XtRvvMin XtLib.XtOuter XtLib.XtPhase XtLib.XtStrip XtLib.XtRvvUl XtLib.XtRvvAlt XtLib.XtRvvAuto XtLib.XtRvvAuto2 XtLib.XtRvvAuto3.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

(* unconditional stride asserts of the x24 kernels: xt_strideok_all E w h s = 1  <->  E * h <= s *)
Ltac vc_soa :=
  repeat match goal with
  | H : xt_strideok_all ?E ?w ?h ?s = 1 |- _ => apply (proj1 (xt_strideok_all_iff E w h s)) in H
  end.

(* every pointer value that is a wrapped sum below 2^64 collapses (the side condition is the bound facts of the context) *)
Ltac vc_ulall :=
  repeat match goal with
  | H : context [unsigned_last_nbits ?e 64] |- _ => rewrite (xt_ul_small e ltac:(split; lia)) in H
  end.

Ltac vc_false24 := intros; vc_soa; vc_sz; vc_geomfacts; vc_ul; vc_modsmall; first [ lia | nia ].

(* geometry facts: products with the strides *)
Ltac vc_pf24 BH BW OS IS g bh vl :=
  unfold xt_nout, xt_nin_rows in *;
  try (pose proof (Z.mul_nonneg_nonneg (BH - 1) IS ltac:(lia) ltac:(lia)));
  try (pose proof (Z.mul_nonneg_nonneg (BW - 1) OS ltac:(lia) ltac:(lia)));
  try (pose proof (Z.mul_nonneg_nonneg (BH - bh) IS ltac:(lia) ltac:(lia)));
  try (pose proof (xt_mono_mul (BH - bh) (BH - 1) IS ltac:(lia) ltac:(lia)));
  try (pose proof (Z.mul_nonneg_nonneg g OS ltac:(lia) ltac:(lia)));
  try (pose proof (xt_mono_mul g (BW - 1) OS ltac:(lia) ltac:(lia)));
  try (pose proof (xt_mono_mul vl bh IS ltac:(lia) ltac:(lia)));
  try (pose proof (Z.mul_nonneg_nonneg (vl - 1) IS ltac:(lia) ltac:(lia))).

Ltac vc_ulrw24 PI PO OS IS BH g bh :=
  try (rewrite (xt_ul_small (PI + 3 * g) ltac:(split; lia)) in *);
  try (rewrite (xt_ul_small (PO + g * OS) ltac:(split; lia)) in *);
  try (rewrite (xt_ul_small (PI + 3 * g + (BH - bh) * IS) ltac:(split; lia)) in *).

(* the whole-row facts without the row variables (loop entry) *)
Ltac vc_pf24e BH BW OS IS :=
  unfold xt_nout, xt_nin_rows in *;
  try (pose proof (Z.mul_nonneg_nonneg (BH - 1) IS ltac:(lia) ltac:(lia)));
  try (pose proof (Z.mul_nonneg_nonneg (BW - 1) OS ltac:(lia) ltac:(lia))).
