(* Bit-level vocabulary shared by all RmaxF32 libraries: a binary32 value is carried through the
   lane/list level as its 32-bit pattern, a Z in [0, 2^32).  Same definitions as the other float
   packages (bits32 = FloatLib.bits_of_fp32). *)
From Coq Require Import ZArith Bool Lia.
From compcert.lib Require Import Integers.
From SimpleC.SL Require Import FloatLib.
Local Open Scope Z_scope.

Definition M32 : Z := 4294967296.
Definition bits32 (x : fp32) : Z := bits_of_fp32 x.
Definition of32 (z : Z) : fp32 := fp32_of_bits z.

Lemma bits32_range : forall x, 0 <= bits32 x < M32.
Proof.
  intros x. pose proof (bits_of_float_value_range x (bits_of_fp32 x) eq_refl) as H.
  unfold bits32, M32. unfold Int.max_unsigned in H. simpl in H. lia.
Qed.

Lemma of32_bits32 : forall x, of32 (bits32 x) = x.
Proof.
  intros x. unfold of32, bits32, fp32_of_bits, bits_of_fp32, Bits.b32_of_bits, Bits.bits_of_b32.
  exact (Bits.binary_float_of_bits_of_binary_float 23 8 _ _ _ x).
Qed.

Lemma bits32_of32 : forall z, 0 <= z < M32 -> bits32 (of32 z) = z.
Proof.
  intros z Hz. unfold of32, bits32, fp32_of_bits, bits_of_fp32, Bits.b32_of_bits, Bits.bits_of_b32.
  apply (Bits.bits_of_binary_float_of_bits 23 8 _ _ _ z). unfold M32 in Hz. simpl. lia.
Qed.
