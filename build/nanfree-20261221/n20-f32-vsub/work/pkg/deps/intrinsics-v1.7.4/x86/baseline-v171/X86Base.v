(* X86Base: lane-level semantics of the x86 (SSE/AVX/AVX2/FMA3) intrinsics of the Vekto unified contract library.
   Self-contained: only the Coq standard library, Flocq, QCP's ListLib (Znth/Zseq) and the `fp32` type/bit conversions of
   FloatLib.  QCP's fp32_add/fp32_mul etc. are NOT used (their NaN result is the constant 0x7F800001, which hardware never
   produces); every floating-point operation below follows the Intel SDM pseudocode for NaN handling:
     * a NaN operand: result is the (first) NaN operand with the quiet bit (bit 22) set, payload and sign kept;
     * no NaN operand but an invalid operation (0*Inf, Inf-Inf, 0/0, Inf/Inf, sqrt of a negative): the default NaN 0xFFC00000;
     * MAXPS/MINPS return the SECOND source operand when either is NaN or both are zero.
   Environment premise (ledger): MXCSR RC = RNE, DAZ = 0, FTZ = 0.
   A lane is a 32-bit pattern, a Z in [0, 2^32).  Faithfulness: differential tests against the real instructions
   (lib/x86/difftest); they are evidence, not a proof about the CPU. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import FloatLib.
From compcert.lib Require Import Integers.
Import ListNotations.
Local Open Scope Z_scope.

Definition M32 : Z := 4294967296.
Definition bits32 (x : fp32) : Z := bits_of_fp32 x.
Definition of32 (z : Z) : fp32 := fp32_of_bits z.
Definition s32 (z : Z) : Z := if z <? 2147483648 then z else z - M32.
Definition u32 (z : Z) : Z := z mod M32.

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

(* ------------------------------------------------------------------ list generation *)
Definition agen {A : Type} (n : Z) (g : Z -> A) : list A := map g (Zseq 0 (Z.to_nat n)).
Definition lw1 (n : Z) (f : Z -> Z) (X : list Z) : list Z := agen n (fun j => f (Znth j X 0)).
Definition lw2 (n : Z) (f : Z -> Z -> Z) (X Y : list Z) : list Z := agen n (fun j => f (Znth j X 0) (Znth j Y 0)).
Definition lw3 (n : Z) (f : Z -> Z -> Z -> Z) (X Y W : list Z) : list Z :=
  agen n (fun j => f (Znth j X 0) (Znth j Y 0) (Znth j W 0)).

Lemma Zlength_agen : forall {A : Type} n (g : Z -> A), 0 <= n -> Zlength (agen n g) = n.
Proof.
  intros A n g H. unfold agen. rewrite Zlength_correct, length_map, Zseq_length. lia.
Qed.

Lemma Znth_agen : forall {A : Type} n (g : Z -> A) j d, 0 <= j < n -> Znth j (agen n g) d = g j.
Proof.
  intros A n g j d H. unfold agen, Znth.
  assert (Hl : (Z.to_nat j < length (map g (Zseq 0 (Z.to_nat n))))%nat)
    by (rewrite length_map, Zseq_length; lia).
  rewrite (nth_indep _ d (g 0) Hl).
  rewrite (map_nth g (Zseq 0 (Z.to_nat n)) 0 (Z.to_nat j)).
  rewrite Zseq_nth by lia. f_equal. lia.
Qed.

(* two lists of the same length n with equal entries are equal *)
Lemma list_ext_Z : forall (A B : list Z) n,
  Zlength A = n -> Zlength B = n -> (forall j, 0 <= j < n -> Znth j A 0 = Znth j B 0) -> A = B.
Proof.
  intros A B n HA HB H.
  apply (nth_ext A B 0 0).
  - rewrite Zlength_correct in HA, HB. lia.
  - intros k Hk. rewrite Zlength_correct in HA. specialize (H (Z.of_nat k) ltac:(lia)).
    unfold Znth in H. rewrite Nat2Z.id in H. exact H.
Qed.

(* ------------------------------------------------------------------ bytes, halves, words *)
Definition byte (w k : Z) : Z := (w / 256 ^ k) mod 256.
Definition s8 (b : Z) : Z := if b <? 128 then b else b - 256.
Definition s16 (h : Z) : Z := if h <? 32768 then h else h - 65536.
Definition half (w k : Z) : Z := (w / 65536 ^ k) mod 65536.
Definition pk4 (b0 b1 b2 b3 : Z) : Z := (b0 mod 256) + 256 * (b1 mod 256) + 65536 * (b2 mod 256) + 16777216 * (b3 mod 256).
Definition pk2 (h0 h1 : Z) : Z := (h0 mod 65536) + 65536 * (h1 mod 65536).
Definition sat8 (x : Z) : Z := Z.max (-128) (Z.min 127 x).
Definition sat16 (x : Z) : Z := Z.max (-32768) (Z.min 32767 x).

(* ------------------------------------------------------------------ binary32 NaN conventions *)
Definition isnan32 (z : Z) : bool := (2139095040 <? Z.land z 2147483647).
Definition quiet (z : Z) : Z := Z.lor z 4194304.
Definition dnan : Z := 4290772992.          (* 0xFFC00000: the x86 "QNaN floating-point indefinite" *)
Definition SIGN : Z := 2147483648.

Definition dnan_pl : positive := 4194304%positive.
Lemma dnan_pl_valid : Binary.nan_pl 24 dnan_pl = true.
Proof. reflexivity. Qed.
Definition dnan_f : fp32 := @Binary.B754_nan 24 128 true dnan_pl dnan_pl_valid.
Definition dn1 (_ : fp32) : { x : fp32 | Binary.is_nan 24 128 x = true } := exist _ dnan_f (eq_refl : Binary.is_nan 24 128 dnan_f = true).
Definition dn2 (_ _ : fp32) : { x : fp32 | Binary.is_nan 24 128 x = true } := exist _ dnan_f (eq_refl : Binary.is_nan 24 128 dnan_f = true).
Definition dn3 (_ _ _ : fp32) : { x : fp32 | Binary.is_nan 24 128 x = true } := exist _ dnan_f (eq_refl : Binary.is_nan 24 128 dnan_f = true).

(* IEEE core (RNE); the NaN selector is only reached for an invalid operation (no NaN operand) and gives 0xFFC00000 *)
Definition core_add (a b : Z) : Z := bits32 (Binary.Bplus 24 128 eq_refl eq_refl dn2 mode_NE (of32 a) (of32 b)).
Definition core_sub (a b : Z) : Z := bits32 (Binary.Bminus 24 128 eq_refl eq_refl dn2 mode_NE (of32 a) (of32 b)).
Definition core_mul (a b : Z) : Z := bits32 (Binary.Bmult 24 128 eq_refl eq_refl dn2 mode_NE (of32 a) (of32 b)).
Definition core_div (a b : Z) : Z := bits32 (Binary.Bdiv 24 128 eq_refl eq_refl dn2 mode_NE (of32 a) (of32 b)).
Definition core_fma (a b c : Z) : Z := bits32 (Binary.Bfma 24 128 eq_refl eq_refl dn3 mode_NE (of32 a) (of32 b) (of32 c)).
Definition core_sqrt (a : Z) : Z := bits32 (Binary.Bsqrt 24 128 eq_refl eq_refl dn1 mode_NE (of32 a)).

(* SDM rule for two-operand instructions: first NaN source operand, quieted *)
Definition nan2 (f : Z -> Z -> Z) (a b : Z) : Z :=
  if isnan32 a then quiet a else if isnan32 b then quiet b else f a b.
Definition l_add_ps (a b : Z) : Z := nan2 core_add a b.
Definition l_sub_ps (a b : Z) : Z := nan2 core_sub a b.
Definition l_mul_ps (a b : Z) : Z := nan2 core_mul a b.
Definition l_div_ps (a b : Z) : Z := nan2 core_div a b.
Definition l_sqrt_ps (a : Z) : Z := if isnan32 a then quiet a else core_sqrt a.
(* instruction-level reference for the fused operations: with a NaN operand the first NaN among a, b, c, quieted *)
Definition nan_in3 (a b c : Z) : bool := isnan32 a || isnan32 b || isnan32 c.
Definition fma_pick (a b c : Z) : Z := if isnan32 a then quiet a else if isnan32 b then quiet b else quiet c.
Definition l_fmadd_ps (a b c : Z) : Z := if nan_in3 a b c then fma_pick a b c else core_fma a b c.
Definition l_fmsub_ps (a b c : Z) : Z := if nan_in3 a b c then fma_pick a b c else core_fma a b (Z.lxor c SIGN).
Definition l_fnmadd_ps (a b c : Z) : Z := if nan_in3 a b c then fma_pick a b c else core_fma (Z.lxor a SIGN) b c.

(* MAXPS / MINPS: a > b ? a : b (second operand if either is NaN or both are zero) *)
Definition l_max_ps (a b : Z) : Z :=
  match Binary.Bcompare 24 128 (of32 a) (of32 b) with Some Gt => a | _ => b end.
Definition l_min_ps (a b : Z) : Z :=
  match Binary.Bcompare 24 128 (of32 a) (of32 b) with Some Lt => a | _ => b end.

(* ---- relations (hardware/compilers may commute the operands, or fuse/negate differently) *)
Definition ok_add_ps (a b r : Z) : Prop := r = l_add_ps a b \/ r = l_add_ps b a.
Definition ok_mul_ps (a b r : Z) : Prop := r = l_mul_ps a b \/ r = l_mul_ps b a.
Definition okb_add_ps (a b r : Z) : bool := (r =? l_add_ps a b) || (r =? l_add_ps b a).
Definition okb_mul_ps (a b r : Z) : bool := (r =? l_mul_ps a b) || (r =? l_mul_ps b a).

(* FMA family: with a NaN operand the result is quiet(x) or quiet(x) with flipped sign for some NaN operand x
   (compilers lower fmsub/fnmadd as fma with a negated operand, and which NaN operand wins depends on the operand
   order the compiler picks); without NaN operands the result is the IEEE value (invalid operation: 0xFFC00000). *)
Definition okb_fma_nan (a b c r : Z) : bool :=
  (isnan32 a && ((r =? quiet a) || (r =? Z.lxor (quiet a) SIGN))) ||
  (isnan32 b && ((r =? quiet b) || (r =? Z.lxor (quiet b) SIGN))) ||
  (isnan32 c && ((r =? quiet c) || (r =? Z.lxor (quiet c) SIGN))).
Definition okb_fmadd_ps (a b c r : Z) : bool :=
  if nan_in3 a b c then okb_fma_nan a b c r else r =? core_fma a b c.
Definition okb_fmsub_ps (a b c r : Z) : bool :=
  if nan_in3 a b c then okb_fma_nan a b c r else r =? core_fma a b (Z.lxor c SIGN).
Definition okb_fnmadd_ps (a b c r : Z) : bool :=
  if nan_in3 a b c then okb_fma_nan a b c r else r =? core_fma (Z.lxor a SIGN) b c.
Definition ok_fmadd_ps (a b c r : Z) : Prop := okb_fmadd_ps a b c r = true.
Definition ok_fmsub_ps (a b c r : Z) : Prop := okb_fmsub_ps a b c r = true.
Definition ok_fnmadd_ps (a b c r : Z) : Prop := okb_fnmadd_ps a b c r = true.
Lemma okb_add_ps_iff : forall a b r, okb_add_ps a b r = true <-> ok_add_ps a b r.
Proof. intros. unfold okb_add_ps, ok_add_ps. rewrite orb_true_iff, !Z.eqb_eq. tauto. Qed.
Lemma okb_mul_ps_iff : forall a b r, okb_mul_ps a b r = true <-> ok_mul_ps a b r.
Proof. intros. unfold okb_mul_ps, ok_mul_ps. rewrite orb_true_iff, !Z.eqb_eq. tauto. Qed.

(* ------------------------------------------------------------------ float compare (vcmpps) *)
(* imm mod 16 selects the predicate; imm in 16..31 differ only in the signalling behaviour (not modelled: exceptions are masked) *)
Definition l_cmp_ps (imm a b : Z) : Z :=
  let c := Binary.Bcompare 24 128 (of32 a) (of32 b) in
  let t := match imm mod 16 with
    | 0 => match c with Some Eq => true | _ => false end                      (* EQ_OQ *)
    | 1 => match c with Some Lt => true | _ => false end                      (* LT_OS *)
    | 2 => match c with Some Lt | Some Eq => true | _ => false end            (* LE_OS *)
    | 3 => match c with None => true | _ => false end                         (* UNORD_Q *)
    | 4 => match c with Some Eq => false | _ => true end                      (* NEQ_UQ *)
    | 5 => match c with Some Lt => false | _ => true end                      (* NLT_US *)
    | 6 => match c with Some Lt | Some Eq => false | _ => true end            (* NLE_US *)
    | 7 => match c with None => false | _ => true end                         (* ORD_Q *)
    | 8 => match c with Some Eq | None => true | _ => false end               (* EQ_UQ *)
    | 9 => match c with Some Gt | Some Eq => false | _ => true end            (* NGE_US *)
    | 10 => match c with Some Gt => false | _ => true end                     (* NGT_US *)
    | 11 => false                                                             (* FALSE_OQ *)
    | 12 => match c with Some Eq | None => false | _ => true end              (* NEQ_OQ *)
    | 13 => match c with Some Gt | Some Eq => true | _ => false end           (* GE_OS *)
    | 14 => match c with Some Gt => true | _ => false end                     (* GT_OS *)
    | _ => true                                                               (* TRUE_UQ *)
    end in
  if t then 4294967295 else 0.

(* ------------------------------------------------------------------ integer lanes *)
Definition l_add_epi32 (a b : Z) : Z := (a + b) mod M32.
Definition l_sub_epi32 (a b : Z) : Z := (a - b) mod M32.
Definition l_mullo_epi32 (a b : Z) : Z := (a * b) mod M32.
Definition l_cmpgt_epi32 (a b : Z) : Z := if s32 b <? s32 a then 4294967295 else 0.
Definition l_slli_epi32 (imm a : Z) : Z := if imm <? 32 then (a * 2 ^ imm) mod M32 else 0.
Definition l_srli_epi32 (imm a : Z) : Z := if imm <? 32 then a / 2 ^ imm else 0.
(* VPSRAD with a count vector: the count is the low 64 bits of the second operand; counts above 31 fill with the sign *)
Definition l_sra_epi32 (cnt a : Z) : Z := (Z.shiftr (s32 a) (Z.min cnt 31)) mod M32.
Definition l_blendv_ps (a b m : Z) : Z := if Z.testbit m 31 then b else a.
Definition l_blendv_epi8 (a b m : Z) : Z :=
  pk4 (if Z.testbit m 7 then byte b 0 else byte a 0) (if Z.testbit m 15 then byte b 1 else byte a 1)
      (if Z.testbit m 23 then byte b 2 else byte a 2) (if Z.testbit m 31 then byte b 3 else byte a 3).
Definition lb2 (f : Z -> Z -> Z) (a b : Z) : Z := pk4 (f (byte a 0) (byte b 0)) (f (byte a 1) (byte b 1)) (f (byte a 2) (byte b 2)) (f (byte a 3) (byte b 3)).
Definition lb2s (f : Z -> Z -> Z) (a b : Z) : Z := pk4 (f (s8 (byte a 0)) (s8 (byte b 0))) (f (s8 (byte a 1)) (s8 (byte b 1)))
                                                       (f (s8 (byte a 2)) (s8 (byte b 2))) (f (s8 (byte a 3)) (s8 (byte b 3))).
Definition l_max_epu8 (a b : Z) : Z := lb2 Z.max a b.
Definition l_min_epu8 (a b : Z) : Z := lb2 Z.min a b.
Definition l_max_epi8 (a b : Z) : Z := lb2s Z.max a b.
Definition l_min_epi8 (a b : Z) : Z := lb2s Z.min a b.
Definition l_sub_epi8 (a b : Z) : Z := lb2 (fun x y => x - y) a b.
Definition l_subs_epi8 (a b : Z) : Z := lb2s (fun x y => sat8 (x - y)) a b.
Definition l_adds_epi16 (a b : Z) : Z := pk2 (sat16 (s16 (half a 0) + s16 (half b 0))) (sat16 (s16 (half a 1) + s16 (half b 1))).
Definition l_xor (a b : Z) : Z := Z.lxor a b.
Definition l_and (a b : Z) : Z := Z.land a b.
Definition l_or (a b : Z) : Z := Z.lor a b.
Definition l_andnot (a b : Z) : Z := Z.land (Z.lnot a) b mod M32.
Definition l_cvtepi32_ps (a : Z) : Z := bits32 (Binary.binary_normalize 24 128 eq_refl eq_refl mode_NE (s32 a) 0 false).

(* ------------------------------------------------------------------ v1.7.0 additions (nothing above is changed) *)
(* byte k / 16-bit half k of a register given as a list of 32-bit lanes (little endian) *)
Definition bsel (X : list Z) (k : Z) : Z := byte (Znth (k / 4) X 0) (k mod 4).
Definition hsel (X : list Z) (k : Z) : Z := half (Znth (k / 2) X 0) (k mod 2).
Definition sat_u8 (x : Z) : Z := Z.max 0 (Z.min 255 x).
(* partially initialised windows (same names and meaning as the NEON library, NeonLib.v) *)
Definition some_all {A : Type} (L : list A) : list (option A) := map (@Some A) L.
Definition some_pre {A : Type} (L : list A) (u : Z) : list (option A) := map (@Some A) L ++ repeat None (Z.to_nat u).
