(* The float literal 12582912.0 (the magic bias) as the bit pattern 0x4B400000.  Proofs copied from the (approved) w07
   PreluChain.v (magic_B2R .. magic_real), adapted only in the header. *)
From Coq Require Import ZArith Reals Lia Psatz List.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import SeparationLogic FloatLib.
Local Open Scope Z_scope.

Definition magic : fp32 := fp32_of_bits 1262485504.

Lemma magic_B2R : Binary.B2R 24 128 magic = IZR 12582912.
Proof.
  unfold magic, fp32_of_bits, b32_of_bits.
  vm_compute (binary_float_of_bits 23 8 _ _ _ 1262485504).
  simpl. unfold F2R. simpl. lra.
Qed.

Lemma magic_gen : generic_format radix2 fexp32 (IZR 12582912).
Proof.
  rewrite <- magic_B2R.
  pose proof (generic_format_B2R 24 128 magic) as G.
  exact G.
Qed.

Lemma cexp_magic : cexp radix2 fexp32 (IZR 12582912) = 0.
Proof.
  unfold cexp, fexp32, FLT_exp.
  assert (Hm : mag radix2 (IZR 12582912) = 24 :> Z).
  { apply mag_unique. rewrite Rabs_pos_eq by (apply IZR_le; lia).
    replace (24 - 1) with 23 by lia. 
    split; [ | ].
    - replace (bpow radix2 23) with (IZR 8388608) by (simpl; lra). apply IZR_le; lia.
    - replace (bpow radix2 24) with (IZR 16777216) by (simpl; lra). apply IZR_lt; lia. }
  rewrite Hm. reflexivity.
Qed.

Lemma magic_real : fp32_of_real 12582912.0 = magic.
Proof.
  assert (H : (12582912.0)%R = IZR 12582912) by lra. rewrite H.
  unfold fp32_of_real.
  assert (Hr : rounded32 mode_NE (IZR 12582912) = IZR 12582912).
  { unfold rounded32. apply round_generic; [apply valid_rnd_round_mode | exact magic_gen]. }
  rewrite Hr, cexp_magic.
  assert (Hs : scaled_mantissa radix2 fexp32 (IZR 12582912) = IZR 12582912).
  { unfold scaled_mantissa. rewrite cexp_magic. simpl. lra. }
  rewrite Hs, Ztrunc_IZR.
  assert (Hl : Rlt_bool (IZR 12582912) 0 = false).
  { apply Rlt_bool_false. apply IZR_le. lia. }
  rewrite Hl.
  unfold magic, fp32_of_bits, b32_of_bits.
  apply B2R_Bsign_inj; [vm_compute; reflexivity | vm_compute; reflexivity | | vm_compute; reflexivity].
  vm_compute. reflexivity.
Qed.


Lemma magic_bits32 : bits_of_fp32 (fp32_of_real (Rdefinitions.Q2R {| QArith_base.Qnum := 125829120; QArith_base.Qden := 10 |})) = 1262485504.
Proof.
  assert (H : fp32_of_real (Rdefinitions.Q2R {| QArith_base.Qnum := 125829120; QArith_base.Qden := 10 |}) = magic).
  { replace (Rdefinitions.Q2R {| QArith_base.Qnum := 125829120; QArith_base.Qden := 10 |}) with (12582912.0)%R by (unfold Rdefinitions.Q2R; simpl; lra).
    exact magic_real. }
  rewrite H. unfold magic, fp32_of_bits, bits_of_fp32. vm_compute. reflexivity.
Qed.
