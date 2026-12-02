(* Shared bit-level vocabulary for the lane-function contracts (AVX and RVV).
   Lanes of float vectors are QCP binary32 values; integer lanes and masks are
   32-bit patterns represented as Z in [0, 2^32).  fp32_add/sub/mul/div are the
   QCP FloatLib operations (binary32, round-to-nearest-even, NaN results are the
   fixed canonical NaN, so NaN sign/payload of arithmetic results is not modelled). *)
From Coq Require Import ZArith Bool Eqdep_dec Lia.
From compcert.lib Require Import Integers.
From SimpleC.SL Require Import FloatLib.
Local Open Scope Z_scope.

Definition M32 : Z := 4294967296.
Definition bits32 (x : fp32) : Z := bits_of_fp32 x.
Definition of32 (z : Z) : fp32 := fp32_of_bits z.
Definition s32 (z : Z) : Z := if z <? 2147483648 then z else z - M32.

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

Lemma SF2B_congr : forall (x y : SpecFloat.spec_float)
  (Hx : @SpecFloat.valid_binary 24 128 x = true) (Hy : @SpecFloat.valid_binary 24 128 y = true),
  x = y -> @BinarySingleNaN.SF2B 24 128 x Hx = @BinarySingleNaN.SF2B 24 128 y Hy.
Proof.
  intros x y Hx Hy E. subst y.
  f_equal. apply UIP_dec. apply Bool.bool_dec.
Qed.

(* Contract-level relation of a float multiplication whose NaN result is not pinned down: the result is exactly the
   IEEE product when that product is not a NaN, and any NaN when the product is a NaN (hardware: NaN sign/payload
   depend on the ISA and on operand order; the contract only states that the result is a NaN). *)
Definition fp32_mul_ok (a b r : fp32) : Prop :=
  r = fp32_mul a b \/ (fp32_isNaN (fp32_mul a b) /\ fp32_isNaN r).

(* IEEE multiplication is commutative; needed because AVX writes c5*t and RVV
   vfmul.vf can only write t*c5. *)
Lemma fp32_mul_comm : forall x y, fp32_mul x y = fp32_mul y x.
Proof.
  intros x y. unfold fp32_mul, Binary.Bmult.
  destruct x as [sx|sx|sx plx Hplx|sx mx ex Hx]; destruct y as [sy|sy|sy ply Hply|sy my ey Hy]; simpl.
  all: try reflexivity.
  all: try (rewrite (Bool.xorb_comm sx sy); reflexivity).
  f_equal.
  apply SF2B_congr.
  rewrite (Bool.xorb_comm sx sy), (Pos.mul_comm mx my), (Z.add_comm ex ey). reflexivity.
Qed.
