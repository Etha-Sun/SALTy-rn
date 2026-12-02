(* Lane-level facts relating the unified x86 library model (X86Lib.X86Base) and the unified RVV library model
   (VektoRvv.RvvModel / RvvNan) for the float steps of the PReLU pipeline: clamp (max/min), magic-bias add, and
   the operand-order freedom of the x86 add/mul contracts.  All statements are about 32-bit lane patterns. *)
From Coq Require Import ZArith List Lia Bool.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From PreluSpec Require Import FloatComm.
From X86Lib Require X86Base.
From VektoRvv Require RvvModel RvvNan.
Local Open Scope Z_scope.

Module X := X86Base.
Module R := RvvModel.
Module N := RvvNan.

Definition inr32 (z : Z) : Prop := 0 <= z < 4294967296.

(* both models name the same bit conversions *)
Lemma bits32_same : forall x, X.bits32 x = R.bits32 x. Proof. reflexivity. Qed.
Lemma of32_same : forall z, X.of32 z = R.of32 z. Proof. reflexivity. Qed.

Lemma isnan_same : forall z, X.isnan32 z = R.isnan32 z.
Proof.
  intros z. unfold X.isnan32, R.isnan32.
  assert (H : Z.land z 2147483647 = z mod 2147483648).
  { pose proof (Z.land_ones z 31 ltac:(lia)) as E. change (Z.ones 31) with 2147483647 in E.
    rewrite E. reflexivity. }
  rewrite H. reflexivity.
Qed.

Lemma s32_same : forall z, inr32 z -> X.s32 z = R.s32 z.
Proof.
  intros z [H1 H2]. unfold X.s32, R.s32. rewrite (Z.mod_small z 4294967296) by lia.
  reflexivity.
Qed.

Lemma isnan_is_nan : forall z, inr32 z -> R.isnan32 z = Binary.is_nan 24 128 (R.of32 z).
Proof.
  intros z Hz. unfold inr32 in Hz. destruct (R.isnan32 z) eqn:E.
  - symmetry. apply N.isnan32_is_nan; [lia | exact E].
  - destruct (Binary.is_nan 24 128 (R.of32 z)) eqn:E2; [|reflexivity].
    exfalso. pose proof (N.nan_bits_isnan32 _ E2) as H3.
    rewrite (N.bits32_of32 z Hz) in H3. congruence.
Qed.
