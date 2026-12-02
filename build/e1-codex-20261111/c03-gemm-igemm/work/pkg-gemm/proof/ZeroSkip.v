(* Support for the original IGEMM zero-entry optimization under C-017b.
   This proves one FMA step, not the actual C loops or pointer dispatch. *)
From Coq Require Import ZArith Bool Lia.
From Flocq Require Import IEEE754.Binary IEEE754.BinarySingleNaN.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel RvvNan.
From C03Bridge Require Import DomainAudit RepairBridge FmaBridge RvvAccBridge.
From C03Conditions Require Import Conditions.
Local Open Scope Z_scope.

Theorem zero_fma_float_observed : forall (w a:fp32),
  Binary.is_nan 24 128 w=false -> Binary.is_nan 24 128 a=false ->
  Binary.is_nan 24 128
    (Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE
      (Binary.B754_zero 24 128 false) w a)=false ->
  observed_bits
    (bits32 (Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE
      (Binary.B754_zero 24 128 false) w a)) (bits32 a).
Proof.
  intros w a Nw Na Nout.
  destruct w as [sw|sw|sw pw Hw|sw mw ew Hw];
    destruct a as [sa|sa|sa pa Ha|sa ma ea Ha];
    cbn [Binary.Bfma Binary.B2BSN Binary.BSN2B BinarySingleNaN.Bfma
         BinarySingleNaN.Bfma_szero BinarySingleNaN.Bsign Binary.is_nan] in *;
    try discriminate;
    try solve [left; reflexivity];
    try solve [apply zeros_observed];
    rewrite Binary.is_nan_build_nan in Nout; discriminate.
Qed.

Theorem zero_fma_bits_observed : forall w a,
  0<=w<4294967296 -> 0<=a<4294967296 ->
  isnan32 w=false -> isnan32 a=false -> isnan32 (rv_ffma 0 w a)=false ->
  observed_bits (rv_ffma 0 w a) a.
Proof.
  intros w a Hw Ha Nw Na Nout.
  rewrite (isnan_bit_view w Hw) in Nw.
  rewrite (isnan_bit_view a Ha) in Na.
  assert (Hr:0<=rv_ffma 0 w a<4294967296) by
    (unfold rv_ffma; apply NeonLib.bits32_range).
  rewrite (isnan_bit_view (rv_ffma 0 w a) Hr) in Nout.
  unfold rv_ffma in *.
  rewrite RvvNan.of32_bits32 in Nout.
  replace a with (bits32 (of32 a)) at 2 by (apply RvvNan.bits32_of32;assumption).
  change (observed_bits
    (bits32 (Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE
      (Binary.B754_zero 24 128 false) (of32 w) (of32 a))) (bits32 (of32 a))).
  apply zero_fma_float_observed; assumption.
Qed.

Set Printing All.
Print Assumptions zero_fma_float_observed.
Print Assumptions zero_fma_bits_observed.
