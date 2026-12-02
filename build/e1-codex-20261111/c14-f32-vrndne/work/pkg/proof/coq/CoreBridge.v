From Coq Require Import Reals ZArith Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C14 Require Import MagicBinary ConversionBinary.
Open Scope R_scope.

(* The two arithmetic implementations agree on the magnitude branch.
   Input sign restoration, selection masks, and NaN paths are separate obligations. *)
Theorem finite_rounding_core_equivalence : forall x : fp32,
  Binary.is_finite 24 128 x = true ->
  0 <= Binary.B2R 24 128 x <= 8388608 ->
  fp32_eq (fp32_sub (fp32_add x magic32) magic32)
    (of32 (rv_fcvt_f_x (rv_fcvt_x_f (bits32 x)))).
Proof.
  intros x Hfinite Hx.
  destruct (binary32_magic_add_sub x Hfinite Hx) as [Ha Haf].
  assert (Hsigned : -8388608 <= Binary.B2R 24 128 x <= 8388608) by lra.
  destruct (finite_conversion_roundtrip x Hfinite Hsigned) as [Hb Hbf].
  unfold fp32_eq, fp32_compare.
  rewrite Binary.Bcompare_correct by assumption.
  rewrite Ha, Hb. rewrite Rcompare_Eq by reflexivity. reflexivity.
Qed.

Print Assumptions finite_rounding_core_equivalence.
