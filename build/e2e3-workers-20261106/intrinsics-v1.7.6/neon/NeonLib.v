(* NeonLib.v -- unified AArch64 Advanced SIMD (NEON) intrinsic model: ONE specification Coq function per intrinsic.

   Conventions (DESIGN.md, supervisor rulings INTRINSICS-RULINGS 1-9):
   - A vector register is a list of lanes; each lane is the unsigned bit pattern of its width (Z in [0, 2^w)).
     64-bit D registers are lists too (2x32, 8x8, 4x16, ...); packed-u64 forms are only views (NeonView.v).
   - float lanes are 32-bit patterns (QCP-001 / R47).  Signed readings go through s8/s16/s32.
   - Floating point lane functions are the hardware behaviour (Arm ARM pseudocode FPProcessNaNs / FPProcessNaNs3 /
     FPMax / FPMin / FPMulAdd / FPSqrt / FPToFixed / FixedToFP / FPDefaultNaN), NOT QCP's fp32_* NaN results
     (fp32_mul etc. return the single NaN 0x7F800001 for every NaN result, which no hardware produces).
   - Environment premise: AArch64, FPCR.RMode = RN, FZ = 0, DN = 0, AH = 0.
   - Faithfulness of every function: differential test against the real instruction (lib/neon/difftest), not a proof.
   No axiom, no Admitted. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From compcert.lib Require Import Integers.
From Flocq.IEEE754 Require Import Binary Bits.
From SimpleC.SL Require Import FloatLib.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------------------------------------------ *)
(* L0: bits                                                                                                       *)
(* ------------------------------------------------------------------------------------------------------------ *)
Definition M8 : Z := 256.
Definition M16 : Z := 65536.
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

(* signed readings of a pattern *)
Definition s8 (x : Z) : Z := if x <? 128 then x else x - 256.
Definition s16 (x : Z) : Z := if x <? 32768 then x else x - 65536.
Definition s32 (x : Z) : Z := if x <? 2147483648 then x else x - 4294967296.
(* wrap to a pattern *)
Definition w8 (z : Z) : Z := z mod 256.
Definition w16 (z : Z) : Z := z mod 65536.
Definition w32 (z : Z) : Z := z mod 4294967296.
Definition sat (lo hi z : Z) : Z := Z.max lo (Z.min z hi).

(* ------------------------------------------------------------------------------------------------------------ *)
(* L1: register shapes                                                                                            *)
(* ------------------------------------------------------------------------------------------------------------ *)
Definition ngen {A : Type} (n : Z) (g : Z -> A) : list A := map g (Zseq 0 (Z.to_nat n)).
Definition lane (j : Z) (X : list Z) : Z := Znth j X 0.

(* little-endian concatenation of lanes of width w; and the inverse split into n lanes of width w *)
Fixpoint regbits (w : Z) (L : list Z) : Z :=
  match L with [] => 0 | x :: r => x + 2 ^ w * regbits w r end.
Definition regsplit (w n B : Z) : list Z := ngen n (fun j => (B / 2 ^ (w * j)) mod 2 ^ w).
(* vreinterpret*: lanes of width w -> lanes of width w' (n' of them) *)
Definition regcast (w w' n' : Z) (X : list Z) : list Z := regsplit w' n' (regbits w X).

(* ------------------------------------------------------------------------------------------------------------ *)
(* L1: float32 lane functions on bit patterns                                                                     *)
(* ------------------------------------------------------------------------------------------------------------ *)
(* field extraction written with div/mod on patterns in [0, 2^32) (literally Flocq's split_bits) *)
Definition fexp (b : Z) : Z := (b / 8388608) mod 256.
Definition fman (b : Z) : Z := b mod 8388608.
Definition fsgn (b : Z) : bool := 2147483648 <=? b.
Definition isnan (b : Z) : bool := (fexp b =? 255) && negb (fman b =? 0).
Definition issnan (b : Z) : bool := isnan b && (fman b <? 4194304).
Definition isinf (b : Z) : bool := (fexp b =? 255) && (fman b =? 0).
Definition iszero (b : Z) : bool := b mod 2147483648 =? 0.
Definition quiet (b : Z) : Z := if fman b <? 4194304 then b + 4194304 else b.        (* set bit 22 *)
Definition DEFNAN : Z := 2143289344.                    (* 0x7FC00000 *)

(* FPProcessNaNs (two operands): signalling NaN first (op1, op2), then quiet NaN (op1, op2); the result is quietened *)
Definition nl_procnan (x y : Z) : option Z :=
  if issnan x then Some (quiet x) else if issnan y then Some (quiet y)
  else if isnan x then Some x else if isnan y then Some y else None.

(* binary operation through Flocq on non-NaN inputs; a NaN result of non-NaN inputs is an invalid operation: default NaN *)
Definition nl_fbin (f : fp32 -> fp32 -> fp32) (x y : Z) : Z :=
  match nl_procnan x y with
  | Some r => r
  | None => let r := bits32 (f (of32 x) (of32 y)) in if isnan r then DEFNAN else r
  end.
Definition nl_fmul : Z -> Z -> Z := nl_fbin fp32_mul.      (* FMUL *)
Definition nl_fadd : Z -> Z -> Z := nl_fbin fp32_add.      (* FADD *)
Definition nl_fsub : Z -> Z -> Z := nl_fbin fp32_sub.      (* FSUB *)
Definition nl_fdiv : Z -> Z -> Z := nl_fbin fp32_div.      (* FDIV *)

(* order key of a non-NaN pattern (signed magnitude -> integer order; -0 and +0 both 0) *)
Definition fkey (b : Z) : Z := if fsgn b then - (b mod 2147483648) else b.
(* FMAX / FMIN (not the NM variants): NaN propagates (FPProcessNaNs); +0 > -0 *)
Definition nl_fmax (x y : Z) : Z :=
  match nl_procnan x y with
  | Some r => r
  | None => if fkey x <? fkey y then y else if fkey y <? fkey x then x
            else if fkey x =? 0 then (if fsgn x then y else x) else x
  end.
Definition nl_fmin (x y : Z) : Z :=
  match nl_procnan x y with
  | Some r => r
  | None => if fkey x <? fkey y then x else if fkey y <? fkey x then y
            else if fkey x =? 0 then (if fsgn x then x else y) else x
  end.

(* FABS / FNEG: pure sign-bit operations, NaN payload untouched *)
Definition nl_fabs (x : Z) : Z := Z.land x 2147483647.
Definition nl_fneg (x : Z) : Z := if fsgn x then x - 2147483648 else x + 2147483648.

(* FSQRT: NaN input -> same NaN quietened; negative non-zero (incl. -Inf) -> default NaN; else IEEE square root (RN) *)
Definition nl_fsqrt (x : Z) : Z :=
  if isnan x then quiet x
  else if fsgn x && negb (iszero x) then DEFNAN
  else bits32 (Binary.Bsqrt 24 128 eq_refl eq_refl fp32_unary_nan BinarySingleNaN.mode_NE (of32 x)).

(* exact (mantissa, exponent) of a finite pattern *)
Definition fin_me (b : Z) : Z * Z :=
  let ex := fexp b in
  let man := fman b in
  let '(m, e) := if ex =? 0 then (man, -149) else (man + 8388608, ex - 150) in
  ((if fsgn b then - m else m), e).

(* FMLA / FMLS core (FPMulAdd): a + x*y with one rounding.  Order of the NaN rules: sNaN a, sNaN x, sNaN y, then (qNaN a with
   inf*0 -> default NaN), then qNaN a, qNaN x, qNaN y; invalid operations give the default NaN. *)
Definition nl_fma (a x y : Z) : Z :=
  if issnan a then quiet a else if issnan x then quiet x else if issnan y then quiet y
  else if isnan a && ((isinf x && iszero y) || (iszero x && isinf y)) then DEFNAN
  else if isnan a then a else if isnan x then x else if isnan y then y
  else
    let sp := xorb (fsgn x) (fsgn y) in
    if (isinf x && iszero y) || (iszero x && isinf y) then DEFNAN
    else if isinf x || isinf y then
      (if isinf a && negb (Bool.eqb (fsgn a) sp) then DEFNAN else (if sp then 4286578688 else 2139095040))
    else if isinf a then a
    else
      let '(mx, ex) := fin_me x in
      let '(my, ey) := fin_me y in
      let '(ma, ea) := fin_me a in
      let mp := mx * my in
      let ep := ex + ey in
      let E := Z.min ep ea in
      let M := mp * 2 ^ (ep - E) + ma * 2 ^ (ea - E) in
      let pz := iszero x || iszero y in
      let szero := if pz && iszero a then (sp && fsgn a) else false in
      bits32 (Binary.binary_normalize 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE M E szero).
(* the four fused/unfused families of the ACLE:
   vfmaq(a,b,c) = a + b*c  (FMLA, one rounding);  vfmsq(a,b,c) = a - b*c (FMLS, one rounding);
   vmlaq(a,b,c) = a + (b*c) and vmlsq(a,b,c) = a - (b*c) with the product rounded first (premise -ffp-contract=off). *)
Definition nl_fmla (a x y : Z) : Z := nl_fma a x y.
Definition nl_fmls (a x y : Z) : Z := nl_fma a (nl_fneg x) y.   (* FMLS negates the first multiplicand (FPNeg), also for NaN *)
Definition nl_mla (a x y : Z) : Z := nl_fadd a (nl_fmul x y).
Definition nl_mls (a x y : Z) : Z := nl_fsub a (nl_fmul x y).

(* SCVTF (int32 -> binary32, RN) and FCVTNS (binary32 -> int32, ties to even, NaN -> 0, saturating) *)
Definition nl_scvtf (a : Z) : Z :=
  bits32 (Binary.binary_normalize 24 128 eq_refl eq_refl BinarySingleNaN.mode_NE (s32 a) 0 false).
Definition nl_fcvtns (b : Z) : Z :=
  if isnan b then 0
  else
    let sgn := fsgn b in
    let mag :=
      if isinf b then 4294967296
      else
        let ex := fexp b in
        if ex =? 0 then 0
        else
          let m := fman b + 8388608 in
          let e := ex - 150 in
          if 0 <=? e then Z.min (m * 2 ^ e) 4294967296
          else
            let sh := - e in
            let q := Z.shiftr m sh in
            let r := Z.land m (2 ^ sh - 1) in
            let half := 2 ^ (sh - 1) in
            if (half <? r) || ((r =? half) && Z.odd q) then q + 1 else q in
    w32 (sat (-2147483648) 2147483647 (if sgn then - mag else mag)).

(* ------------------------------------------------------------------------------------------------------------ *)
(* L1: integer lane functions (patterns in, pattern out)                                                          *)
(* ------------------------------------------------------------------------------------------------------------ *)
Definition nl_smax8 (a b : Z) : Z := if s8 a <? s8 b then b else a.
Definition nl_smin8 (a b : Z) : Z := if s8 b <? s8 a then b else a.
Definition nl_umax (a b : Z) : Z := Z.max a b.
Definition nl_umin (a b : Z) : Z := Z.min a b.
Definition nl_and (a b : Z) : Z := Z.land a b.
Definition nl_orr (a b : Z) : Z := Z.lor a b.
Definition nl_clt32 (a b : Z) : Z := if s32 a <? s32 b then 4294967295 else 0.
Definition nl_bsl32 (m a b : Z) : Z := Z.lor (Z.land m a) (Z.land (Z.lxor m 4294967295) b).
Definition nl_qmovn_s32 (a : Z) : Z := w16 (sat (-32768) 32767 (s32 a)).
Definition nl_qmovn_s16 (a : Z) : Z := w8 (sat (-128) 127 (s16 a)).
Definition nl_qadd_s16 (a b : Z) : Z := w16 (sat (-32768) 32767 (s16 a + s16 b)).
Definition nl_movl_s16 (a : Z) : Z := w32 (s16 a).
Definition nl_addw_s8 (a b : Z) : Z := w16 (s16 a + s8 b).
Definition nl_subl_s8 (a b : Z) : Z := w16 (s8 a - s8 b).
Definition nl_mul32 (a b : Z) : Z := w32 (a * b).
Definition nl_mla32 (a b c : Z) : Z := w32 (a + b * c).
(* SRSHL on 32-bit lanes: the shift amount is the signed low byte of b; negative = rounding shift right *)
Definition nl_rshl32 (a b : Z) : Z :=
  let n := s8 (w8 b) in
  if 0 <=? n then w32 (s32 a * 2 ^ n)
  else w32 (Z.shiftr (s32 a + 2 ^ (- n - 1)) (- n)).
Definition nl_shl32 (a n : Z) : Z := w32 (a * 2 ^ n).      (* vshlq_n_u32 *)

(* ------------------------------------------------------------------------------------------------------------ *)
(* L2: register functions.  Name = n_<intrinsic>; Q/D shapes fixed by the intrinsic.                              *)
(* ------------------------------------------------------------------------------------------------------------ *)
Definition map1 (n : Z) (f : Z -> Z) (X : list Z) : list Z := ngen n (fun j => f (lane j X)).
Definition map2 (n : Z) (f : Z -> Z -> Z) (X Y : list Z) : list Z := ngen n (fun j => f (lane j X) (lane j Y)).
Definition map3 (n : Z) (f : Z -> Z -> Z -> Z) (X Y W : list Z) : list Z := ngen n (fun j => f (lane j X) (lane j Y) (lane j W)).
Definition rep (n x : Z) : list Z := ngen n (fun _ => x).

(* ---- float32x4 / float32x2 ---- *)
Definition n_vdupq_n_f32 (c : fp32) : list Z := rep 4 (bits32 c).
Definition n_vmulq_f32 := map2 4 nl_fmul.
Definition n_vaddq_f32 := map2 4 nl_fadd.
Definition n_vsubq_f32 := map2 4 nl_fsub.
Definition n_vdivq_f32 := map2 4 nl_fdiv.
Definition n_vmaxq_f32 := map2 4 nl_fmax.
Definition n_vminq_f32 := map2 4 nl_fmin.
Definition n_vabsq_f32 := map1 4 nl_fabs.
Definition n_vnegq_f32 := map1 4 nl_fneg.
Definition n_vsqrtq_f32 := map1 4 nl_fsqrt.
Definition n_vfmaq_f32 := map3 4 nl_fmla.
Definition n_vfmsq_f32 := map3 4 nl_fmls.
Definition n_vmlaq_f32 := map3 4 nl_mla.
Definition n_vmlsq_f32 := map3 4 nl_mls.
Definition n_vcvtq_f32_s32 := map1 4 nl_scvtf.
Definition n_vcvtnq_s32_f32 := map1 4 nl_fcvtns.
Definition n_vmax_f32 := map2 2 nl_fmax.
Definition n_vpmax_f32 (X Y : list Z) : list Z := [nl_fmax (lane 0 X) (lane 1 X); nl_fmax (lane 0 Y) (lane 1 Y)].
Definition n_vget_low_f32 (X : list Z) : list Z := ngen 2 (fun j => lane j X).
Definition n_vget_high_f32 (X : list Z) : list Z := ngen 2 (fun j => lane (j + 2) X).
Definition n_vget_lane_f32 (X : list Z) (l : Z) : Z := lane l X.         (* the scalar's bit pattern *)
Definition n_vbslq_f32 := map3 4 nl_bsl32.
Definition n_vreinterpretq_s32_f32 := regcast 32 32 4.
Definition n_vreinterpretq_f32_s32 := regcast 32 32 4.
Definition n_vreinterpretq_u32_f32 := regcast 32 32 4.
Definition n_vreinterpretq_f32_u32 := regcast 32 32 4.

(* ---- 32-bit integer lanes ---- *)
Definition n_vdupq_n_s32 (a : Z) : list Z := rep 4 (w32 a).
Definition n_vmovq_n_s32 (a : Z) : list Z := rep 4 (w32 a).
Definition n_vandq_s32 := map2 4 nl_and.
Definition n_vorrq_s32 := map2 4 nl_orr.
Definition n_vcltq_s32 := map2 4 nl_clt32.
Definition n_vmulq_s32 := map2 4 nl_mul32.
Definition n_vmlaq_s32 := map3 4 nl_mla32.
Definition n_vrshlq_s32 := map2 4 nl_rshl32.
Definition n_vshlq_n_u32 (X : list Z) (n : Z) : list Z := map1 4 (fun a => nl_shl32 a n) X.
Definition n_vqmovn_s32 := map1 4 nl_qmovn_s32.            (* int32x4 -> int16x4 *)
Definition n_vmovl_s16 := map1 4 nl_movl_s16.              (* int16x4 -> int32x4 *)

(* ---- v1.1 additions, second batch (E1 requests c03, c04, c07) ---- *)
(* vdupq_lane_f32 (DUP Vd.4S, Vn.S[l]): the bit pattern of lane l of the D register in all four lanes (no float operation) *)
Definition n_vdupq_lane_f32 (X : list Z) (l : Z) : list Z := rep 4 (lane l X).
Definition n_vmovq_n_f32 (c : fp32) : list Z := rep 4 (bits32 c).
(* vzip1q_f32 (ZIP1 Vd.4S): [a0; b0; a1; b1];  vzip2q_f32 (ZIP2): [a2; b2; a3; b3] *)
Definition n_vzip1q_f32 (X Y : list Z) : list Z := [lane 0 X; lane 0 Y; lane 1 X; lane 1 Y].
Definition n_vzip2q_f32 (X Y : list Z) : list Z := [lane 2 X; lane 2 Y; lane 3 X; lane 3 Y].
(* vfmaq_laneq_f32(a, b, v, l) (FMLA Vd.4S, Vn.4S, Vm.S[l]): a[j] + b[j] * v[l], one rounding, FPMulAdd NaN rules *)
Definition n_vfmaq_laneq_f32 (A B V : list Z) (l : Z) : list Z := ngen 4 (fun j => nl_fma (lane j A) (lane j B) (lane l V)).
(* vcgtq_f32 (FCMGT): all ones if a > b (ordered: false if either is a NaN; +0 = -0), else 0 *)
Definition nl_fcgt (x y : Z) : Z := if isnan x || isnan y then 0 else if fkey y <? fkey x then 4294967295 else 0.
Definition n_vcgtq_f32 := map2 4 nl_fcgt.
(* unsigned 32-bit lanes *)
Definition n_vdupq_n_u32 (a : Z) : list Z := rep 4 (w32 a).
Definition n_vaddq_u32 := map2 4 (fun a b => w32 (a + b)).
Definition n_vbslq_u32 := map3 4 nl_bsl32.
Definition n_vget_low_u32 (X : list Z) : list Z := ngen 2 (fun j => lane j X).
Definition n_vget_high_u32 (X : list Z) : list Z := ngen 2 (fun j => lane (j + 2) X).

(* ---- v1.1 additions (E1 requests c01): SSHR, SMLAL (by element), SSHLL #0, SHL, AND on D registers, DUP ---- *)
(* vshrq_n_s32 (SSHR Vd.4S, Vn.4S, #n), 1 <= n <= 32: arithmetic shift right of the signed lane, encoded back to 32 bits *)
Definition nl_shr_s32 (a n : Z) : Z := w32 (Z.shiftr (s32 a) n).
Definition n_vshrq_n_s32 (X : list Z) (n : Z) : list Z := map1 4 (fun a => nl_shr_s32 a n) X.
(* vmlal_lane_s16(a, b, v, l) (SMLAL Vd.4S, Vn.4H, Vm.H[l]): a[i] + s16(b[i]) * s16(v[l]), non-saturating, wraps modulo 2^32 *)
Definition nl_mlal_s16 (acc b v : Z) : Z := w32 (s32 acc + s16 b * s16 v).
Definition n_vmlal_lane_s16 (A B V : list Z) (l : Z) : list Z := ngen 4 (fun j => nl_mlal_s16 (lane j A) (lane j B) (lane l V)).
(* vmovl_s8 (SSHLL Vd.8H, Vn.8B, #0): sign extension of each byte to 16 bits *)
Definition nl_movl_s8 (a : Z) : Z := w16 (s8 a).
Definition n_vmovl_s8 := map1 8 nl_movl_s8.                (* int8x8 -> int16x8 *)
(* vshl_n_s8 (SHL Vd.8B, Vn.8B, #n), 0 <= n <= 7: left shift, truncated to 8 bits *)
Definition nl_shl8 (a n : Z) : Z := w8 (a * 2 ^ n).
Definition n_vshl_n_s8 (X : list Z) (n : Z) : list Z := map1 8 (fun a => nl_shl8 a n) X.
(* vand_s8 (AND Vd.8B): bitwise on the patterns *)
Definition n_vand_s8 := map2 8 nl_and.
(* vmov_n_s8 (DUP Vd.8B, Wn): the scalar converted to int8_t (mod 2^8) in every lane.  The C conversion of a literal such as
   INT8_C(0xf0) to int8_t is the compiler's (-16); the library receives the already converted int8_t value *)
Definition n_vmov_n_s8 (a : Z) : list Z := rep 8 (w8 a).

(* ---- 16-bit lanes ---- *)
Definition n_vdupq_n_s16 (a : Z) : list Z := rep 8 (w16 a).
Definition n_vqaddq_s16 := map2 8 nl_qadd_s16.
Definition n_vcombine_s16 (X Y : list Z) : list Z := X ++ Y.
Definition n_vget_low_s16 (X : list Z) : list Z := ngen 4 (fun j => lane j X).
Definition n_vget_high_s16 (X : list Z) : list Z := ngen 4 (fun j => lane (j + 4) X).
Definition n_vqmovn_s16 := map1 8 nl_qmovn_s16.            (* int16x8 -> int8x8 *)
Definition n_vaddw_s8 := map2 8 nl_addw_s8.                (* int16x8, int8x8 *)
Definition n_vsubl_s8 := map2 8 nl_subl_s8.                (* int8x8, int8x8 -> int16x8 *)

(* ---- 8-bit lanes ---- *)
Definition n_vdupq_n_s8 (a : Z) : list Z := rep 16 (w8 a).
Definition n_vdupq_n_u8 (a : Z) : list Z := rep 16 (w8 a).
Definition n_vdup_n_s8 (a : Z) : list Z := rep 8 (w8 a).
Definition n_vmaxq_s8 := map2 16 nl_smax8.
Definition n_vminq_s8 := map2 16 nl_smin8.
Definition n_vmaxq_u8 := map2 16 nl_umax.
Definition n_vminq_u8 := map2 16 nl_umin.
Definition n_vmax_s8 := map2 8 nl_smax8.
Definition n_vmin_s8 := map2 8 nl_smin8.
Definition n_vmax_u8 := map2 8 nl_umax.
Definition n_vmin_u8 := map2 8 nl_umin.
(* pairwise: lanes 0..3 from adjacent pairs of the first operand, lanes 4..7 from the second *)
Definition pw8 (f : Z -> Z -> Z) (X Y : list Z) : list Z :=
  ngen 8 (fun j => if j <? 4 then f (lane (2 * j) X) (lane (2 * j + 1) X) else f (lane (2 * (j - 4)) Y) (lane (2 * (j - 4) + 1) Y)).
Definition n_vpmax_s8 := pw8 nl_smax8.
Definition n_vpmin_s8 := pw8 nl_smin8.
Definition n_vpmax_u8 := pw8 nl_umax.
Definition n_vpmin_u8 := pw8 nl_umin.
Definition n_vget_low_s8 (X : list Z) : list Z := ngen 8 (fun j => lane j X).
Definition n_vget_high_s8 (X : list Z) : list Z := ngen 8 (fun j => lane (j + 8) X).
Definition n_vget_low_u8 := n_vget_low_s8.
Definition n_vget_high_u8 := n_vget_high_s8.
Definition n_vcombine_s8 (X Y : list Z) : list Z := X ++ Y.
Definition n_vget_lane_s8 (X : list Z) (l : Z) : Z := s8 (lane l X).      (* int8_t result: signed value *)
Definition n_vget_lane_u8 (X : list Z) (l : Z) : Z := lane l X.
(* EXT: lanes n .. n+7 of the 16-lane concatenation a:b *)
Definition n_vext_s8 (X Y : list Z) (n : Z) : list Z := ngen 8 (fun k => if k + n <? 8 then lane (k + n) X else lane (k + n - 8) Y).
Definition n_vext_u8 := n_vext_s8.
(* table lookup with a 64-byte table (uint8x16x4_t, flat) and 16 indices; index >= 64 gives 0 *)
Definition n_vqtbl4q_u8 (T I : list Z) : list Z := ngen 16 (fun j => let i := lane j I in if i <? 64 then lane i T else 0).

(* ---- reinterpretation between lane widths ---- *)
Definition n_vreinterpret_u16_s8 := regcast 8 16 4.
Definition n_vreinterpret_u32_s8 := regcast 8 32 2.
Definition n_vreinterpret_u16_u8 := regcast 8 16 4.
Definition n_vreinterpret_u32_u8 := regcast 8 32 2.

(* ------------------------------------------------------------------------------------------------------------ *)
(* L3: memory windows                                                                                             *)
(* ------------------------------------------------------------------------------------------------------------ *)
(* loads: the accessed window of the array content, converted to lane patterns *)
Definition win_get {A : Type} (idx N : Z) (L : list A) : list A := sublist idx (idx + N) L.
Definition n_vld1q_f32 (W : list fp32) : list Z := ngen 4 (fun j => bits32 (Znth j W (of32 0))).
Definition n_vld1_f32 (W : list fp32) : list Z := ngen 2 (fun j => bits32 (Znth j W (of32 0))).
Definition n_vld1q_dup_f32 (W : list fp32) : list Z := rep 4 (bits32 (Znth 0 W (of32 0))).
Definition n_vld1_dup_f32 (W : list fp32) : list Z := rep 2 (bits32 (Znth 0 W (of32 0))).
(* int8 / uint8 arrays: CharArray holds signed values, UCharArray unsigned; both convert to the pattern w8 *)
Definition n_vld1q_s8 (W : list Z) : list Z := ngen 16 (fun j => w8 (Znth j W 0)).
Definition n_vld1q_u8 := n_vld1q_s8.
Definition n_vld1_s8 (W : list Z) : list Z := ngen 8 (fun j => w8 (Znth j W 0)).
Definition n_vld1_u8 := n_vld1_s8.
(* int32 arrays (IntArray holds signed values): the lane pattern of each element (v1.1) *)
Definition n_vld1q_s32 (W : list Z) : list Z := ngen 4 (fun j => w32 (Znth j W 0)).
Definition n_vld1q_dup_s32 (W : list Z) : list Z := rep 4 (w32 (Znth 0 W 0)).
Definition n_vld1q_u32 (W : list Z) : list Z := ngen 4 (fun j => w32 (Znth j W 0)).
(* vld1q_lane_f32(p, src, l) (LD1 {Vt.S}[l]): lane l is the pattern of the loaded float (window of one element), the other lanes of src are kept *)
Definition n_vld1q_lane_f32 (W : list fp32) (X : list Z) (l : Z) : list Z := ngen 4 (fun j => if j =? l then bits32 (Znth 0 W (of32 0)) else lane j X).
(* stores: the lane patterns as the content written into the target array (float array: values; signed char array: signed;
   unsigned char array: patterns) *)
Definition n_vst1q_f32 (V : list Z) : list fp32 := ngen 4 (fun j => of32 (lane j V)).
Definition n_vst1_f32 (V : list Z) : list fp32 := ngen 2 (fun j => of32 (lane j V)).
Definition n_vst1_lane_f32 (V : list Z) (l : Z) : list fp32 := [of32 (lane l V)].
Definition n_vst1q_lane_f32 (V : list Z) (l : Z) : list fp32 := [of32 (lane l V)].
Definition n_vst1q_u32 (V : list Z) : list Z := ngen 4 (fun j => lane j V).
Definition n_vst1_u32 (V : list Z) : list Z := ngen 2 (fun j => lane j V).
Definition n_vst1q_u8 (V : list Z) : list Z := ngen 16 (fun j => lane j V).
Definition n_vst1q_s8 (V : list Z) : list Z := ngen 16 (fun j => s8 (lane j V)).
Definition n_vst1_u8 (V : list Z) : list Z := ngen 8 (fun j => lane j V).
Definition n_vst1_s8 (V : list Z) : list Z := ngen 8 (fun j => s8 (lane j V)).
Definition n_vst1_lane_u8 (V : list Z) (l : Z) : list Z := [lane l V].
Definition n_vst1_lane_s8 (V : list Z) (l : Z) : list Z := [s8 (lane l V)].
(* lane stores of a wider lane into a byte array (little endian) *)
Definition bytes_of (w nb x : Z) : list Z := ngen nb (fun k => (x / 2 ^ (8 * k)) mod 256).
Definition n_vst1_lane_u16 (V : list Z) (l : Z) : list Z := bytes_of 16 2 (lane l V).            (* unsigned bytes *)
Definition n_vst1_lane_u32 (V : list Z) (l : Z) : list Z := bytes_of 32 4 (lane l V).
Definition n_vst1_lane_u16_sb (V : list Z) (l : Z) : list Z := map s8 (n_vst1_lane_u16 V l).    (* signed-char buffer *)
Definition n_vst1_lane_u32_sb (V : list Z) (l : Z) : list Z := map s8 (n_vst1_lane_u32 V l).

(* ------------------------------------------------------------------------------------------------------------ *)
(* relations for C-level non-determinism (DESIGN 5.3): the C compiler may commute the operands of a commutative       *)
(* operation, which changes the payload/sign of a NaN result when both operands are NaN of the same kind.             *)
(* Each relation is defined through a decidable boolean (so the differential test can evaluate it); the readable      *)
(* statement is the `_iff` lemma in NeonLibFacts.v.                                                                   *)
(* ------------------------------------------------------------------------------------------------------------ *)
Definition leqb (x y : list Z) : bool := if list_eq_dec Z.eq_dec x y then true else false.
Definition forall_lanes (n : Z) (p : Z -> bool) : bool := forallb p (map Z.of_nat (seq 0 (Z.to_nat n))).
(* the result is f(X,Y) or f(Y,X) *)
Definition relb_comm (f : list Z -> list Z -> list Z) (X Y R : list Z) : bool := leqb R (f X Y) || leqb R (f Y X).
Definition n_vmulq_f32_rel (X Y R : list Z) : Prop := relb_comm n_vmulq_f32 X Y R = true.
Definition n_vaddq_f32_rel (X Y R : list Z) : Prop := relb_comm n_vaddq_f32 X Y R = true.
(* FMLA: the addend is fixed, the two multiplicands may be exchanged (lane by lane) *)
Definition nl_fma_sw (a x y : Z) : Z := nl_fma a y x.
Definition relb_fma (A X Y R : list Z) : bool :=
  (Zlength R =? 4) && forall_lanes 4 (fun j => (lane j R =? nl_fmla (lane j A) (lane j X) (lane j Y)) || (lane j R =? nl_fma_sw (lane j A) (lane j X) (lane j Y))).
Definition n_vfmaq_f32_rel (A X Y R : list Z) : Prop := relb_fma A X Y R = true.
(* FMLS: the compiler emits either FMLS (FNEG applied to its first operand register) or FNEG + FMLA, with the two multiplicands in
   either order and the negation attached to either of them: four candidates per lane (they differ only for NaN operands) *)
Definition relb_fms (A X Y R : list Z) : bool :=
  (Zlength R =? 4) && forall_lanes 4 (fun j =>
    let a := lane j A in let x := lane j X in let y := lane j Y in let r := lane j R in
    (r =? nl_fma a (nl_fneg x) y) || (r =? nl_fma a y (nl_fneg x)) || (r =? nl_fma a (nl_fneg y) x) || (r =? nl_fma a x (nl_fneg y))).
Definition n_vfmsq_f32_rel (A X Y R : list Z) : Prop := relb_fms A X Y R = true.
(* vfmaq_laneq_f32: per lane a + b[j]*v[l]; the compiler may expand the lane into a vector first and then exchange the multiplicands *)
Definition relb_fma_laneq (A B V : list Z) (l : Z) (R : list Z) : bool :=
  (Zlength R =? 4) && forall_lanes 4 (fun j =>
    let a := lane j A in let b := lane j B in let v := lane l V in
    (lane j R =? nl_fma a b v) || (lane j R =? nl_fma a v b)).
Definition n_vfmaq_laneq_f32_rel (A B V : list Z) (l : Z) (R : list Z) : Prop := relb_fma_laneq A B V l R = true.
(* v1.4: vld1q_f32 from an array whose first m cells are defined and the rest (up to the array length) are undefined (same modelling
   assumption as R47: a read of an undefined cell yields SOME 32-bit pattern).  Window = cells idx..idx+3; lane j is determined iff idx+j < m. *)
Definition relb_ld1q_part (idx m : Z) (L : list fp32) (R : list Z) : bool :=
  (Zlength R =? 4) && forall_lanes 4 (fun j =>
    (0 <=? lane j R) && (lane j R <? 4294967296) && (if idx + j <? m then lane j R =? bits32 (Znth (idx + j) L (of32 0)) else true)).
Definition n_vld1q_f32_part_rel (idx m : Z) (L : list fp32) (R : list Z) : Prop := relb_ld1q_part idx m L R = true.
(* v1.5: the same partial-window load for vld1q_u32 (array of uint32 cells; lane idx+j < m determined, the others some 32-bit pattern) *)
Definition relb_ld1q_u32_part (idx m : Z) (L : list Z) (R : list Z) : bool :=
  (Zlength R =? 4) && forall_lanes 4 (fun j =>
    (0 <=? lane j R) && (lane j R <? 4294967296) && (if idx + j <? m then lane j R =? w32 (Znth (idx + j) L 0) else true)).
Definition n_vld1q_u32_part_rel (idx m : Z) (L : list Z) (R : list Z) : Prop := relb_ld1q_u32_part idx m L R = true.
(* v1.6: per-cell definedness.  A window of cells is a list (option _): Some v = the cell is defined and holds v, None = the cell may be undefined.
   A Some lane returns the exact bits; a None lane returns SOME 32-bit pattern (modelling assumption of the same kind as R47).
   Resource (QCP library predicate): FloatArray::mixed_full / UIntArray::mixed_full (cells returned unchanged). *)
Definition some_all {A : Type} (L : list A) : list (option A) := map (@Some A) L.
Definition some_pre {A : Type} (L : list A) (u : Z) : list (option A) := map (@Some A) L ++ repeat None (Z.to_nat u).
Definition relb_ld1q_mix (idx : Z) (S : list (option fp32)) (R : list Z) : bool :=
  (Zlength R =? 4) && forall_lanes 4 (fun j =>
    (0 <=? lane j R) && (lane j R <? 4294967296) && (match Znth (idx + j) S None with Some v => lane j R =? bits32 v | None => true end)).
Definition n_vld1q_f32_mix_rel (idx : Z) (S : list (option fp32)) (R : list Z) : Prop := relb_ld1q_mix idx S R = true.
Definition relb_ld1q_u32_mix (idx : Z) (S : list (option Z)) (R : list Z) : bool :=
  (Zlength R =? 4) && forall_lanes 4 (fun j =>
    (0 <=? lane j R) && (lane j R <? 4294967296) && (match Znth (idx + j) S None with Some v => lane j R =? w32 v | None => true end)).
Definition n_vld1q_u32_mix_rel (idx : Z) (S : list (option Z)) (R : list Z) : Prop := relb_ld1q_u32_mix idx S R = true.
(* vmlaq (two roundings): the product operands and the sum operands may be exchanged *)
Definition relb_mla (A X Y R : list Z) : bool :=
  (Zlength R =? 4) && forall_lanes 4 (fun j =>
    let a := lane j A in let p := nl_fmul (lane j X) (lane j Y) in let q := nl_fmul (lane j Y) (lane j X) in
    (lane j R =? nl_fadd a p) || (lane j R =? nl_fadd a q) || (lane j R =? nl_fadd p a) || (lane j R =? nl_fadd q a)).
Definition n_vmlaq_f32_rel (A X Y R : list Z) : Prop := relb_mla A X Y R = true.
(* vmlsq: FSUB is not commutative, only the product operands may be exchanged *)
Definition relb_mls (A X Y R : list Z) : bool :=
  (Zlength R =? 4) && forall_lanes 4 (fun j =>
    let a := lane j A in let p := nl_fmul (lane j X) (lane j Y) in let q := nl_fmul (lane j Y) (lane j X) in
    (lane j R =? nl_fsub a p) || (lane j R =? nl_fsub a q)).
Definition n_vmlsq_f32_rel (A X Y R : list Z) : Prop := relb_mls A X Y R = true.

(* ------------------------------------------------------------------------------------------------------------ *)
(* generic list facts                                                                                             *)
(* ------------------------------------------------------------------------------------------------------------ *)
Lemma Zlength_ngen : forall {A : Type} n (g : Z -> A), 0 <= n -> Zlength (ngen n g) = n.
Proof.
  intros A n g H. unfold ngen. rewrite Zlength_correct, length_map, Zseq_length. lia.
Qed.

Lemma Znth_ngen : forall {A : Type} n (g : Z -> A) j d, 0 <= j < n -> Znth j (ngen n g) d = g j.
Proof.
  intros A n g j d H. unfold ngen, Znth.
  assert (Hl : (Z.to_nat j < length (map g (Zseq 0 (Z.to_nat n))))%nat)
    by (rewrite length_map, Zseq_length; lia).
  rewrite (nth_indep _ d (g 0) Hl).
  rewrite (map_nth g (Zseq 0 (Z.to_nat n)) 0 (Z.to_nat j)).
  rewrite Zseq_nth by lia. f_equal. lia.
Qed.

(* v1.6: E1 requested integer, permutation, tuple and lane operations. *)
Definition n_vandq_u32 := map2 4 (fun a b => Z.land a b).
Definition n_vextq_f32 (X Y : list Z) (m : Z) : list Z := ngen 4 (fun j => if j+m <? 4 then lane (j+m) X else lane (j+m-4) Y).
Definition n_vfmaq_lane_f32 (A B V : list Z) (l : Z) : list Z := ngen 4 (fun j => nl_fma (lane j A) (lane j B) (lane l V)).
Definition n_vmovq_n_s16 (a : Z) : list Z := rep 8 (w16 a).
Definition n_vaddw_s16 := map2 4 (fun a b => w32 (s32 a + s16 b)).
Definition n_vaddq_s32 := map2 4 (fun a b => w32 (a+b)).
Definition n_vadd_s32 := map2 2 (fun a b => w32 (a+b)).
Definition n_vadd_u32 := map2 2 (fun a b => w32 (a+b)).
Definition n_vget_low_s32 (X : list Z) : list Z := ngen 2 (fun j => lane j X).
Definition n_vextq_s32 (X Y : list Z) (m : Z) : list Z := ngen 4 (fun j => if j+m <? 4 then lane (j+m) X else lane (j+m-4) Y).
Definition n_vextq_u32 (X Y : list Z) (m : Z) : list Z := ngen 4 (fun j => if j+m <? 4 then lane (j+m) X else lane (j+m-4) Y).
Definition n_vgetq_lane_s32 (X : list Z) (l : Z) : Z := s32 (lane l X).
Definition n_vgetq_lane_u32 (X : list Z) (l : Z) : Z := lane l X.
Definition n_vaddw_u16 := map2 4 (fun a b => w32 (a+b)).
Definition n_vaddw_u8 := map2 8 (fun a b => w16 (a+b)).
Definition n_vget_low_u16 (X : list Z) : list Z := ngen 4 (fun j => lane (j+0) X).
Definition n_vget_high_u16 (X : list Z) : list Z := ngen 4 (fun j => lane (j+4) X).
Definition n_vmovq_n_u16 (a : Z) : list Z := rep 8 (w16 a).
Definition n_vdupq_n_u16 (a : Z) : list Z := rep 8 (w16 a).
Definition n_vmov_n_u32 (a : Z) : list Z := rep 2 (w32 a).
Definition n_vdup_n_u32 (a : Z) : list Z := rep 2 (w32 a).
Definition n_vzip_u32 (X Y : list Z) : list Z := [lane 0 X; lane 0 Y; lane 1 X; lane 1 Y].
Definition n_vadd_u16 := map2 4 (fun a b => w16 (a+b)).
Definition n_vand_u16 := map2 4 (fun a b => Z.land a b).
Definition n_vorr_u16 := map2 4 (fun a b => Z.lor a b).
Definition n_vbsl_u16 := map3 4 (fun m a b => Z.lor (Z.land m a) (Z.land (Z.lxor m 65535) b)).
Definition n_vaddq_u16 := map2 8 (fun a b => w16 (a+b)).
Definition n_vandq_u16 := map2 8 (fun a b => Z.land a b).
Definition n_vorrq_u16 := map2 8 (fun a b => Z.lor a b).
Definition n_vbslq_u16 := map3 8 (fun m a b => Z.lor (Z.land m a) (Z.land (Z.lxor m 65535) b)).
Definition n_vcgtq_u32 := map2 4 (fun a b => if b <? a then 4294967295 else 0).
Definition n_vcombine_u16 (X Y : list Z) : list Z := ngen 8 (fun j => if j <? 4 then lane j X else lane (j-4) Y).
Definition n_vext_u16 (X Y : list Z) (m : Z) : list Z := ngen 4 (fun j => if j+m <? 4 then lane (j+m) X else lane (j+m-4) Y).
Definition n_vmaxq_u32 := map2 4 (fun a b => Z.max a b).
Definition n_vmovn_u32 := map1 4 w16.
Definition n_vreinterpret_u32_u16 := regcast 16 32 2.
Definition n_vshrn_n_u32 (X : list Z) (m : Z) : list Z := map1 4 (fun a => w16 (Z.shiftr a m)) X.
Definition n_vdup_n_u8 (a : Z) : list Z := rep 8 (w8 a).
Definition n_vsubl_u8 := map2 8 (fun a b => w16 (a-b)).
Definition n_vreinterpretq_s16_u16 := map1 8 w16.
Definition n_vqmovun_s16 := map1 8 (fun a => sat 0 255 (s16 a)).
Definition n_vcaltq_f32 := map2 4 (fun a b => if isnan a || isnan b then 0 else if nl_fabs a <? nl_fabs b then 4294967295 else 0).
Definition n_vmovq_n_u32 (a : Z) : list Z := rep 4 (w32 a).
Definition n_vorrq_u32 := map2 4 (fun a b => Z.lor a b).
Definition n_vbslq_s16 := map3 8 (fun m a b => Z.lor (Z.land m a) (Z.land (Z.lxor m 65535) b)).
Definition n_vcltq_s16 := map2 8 (fun a b => if s16 a <? s16 b then 65535 else 0).
Definition n_vqrdmulhq_s16 := map2 8 (fun a b => w16 (sat (-32768) 32767 ((s16 a * s16 b + 16384) / 32768))).
Definition n_vshlq_n_s16 (X : list Z) (m : Z) : list Z := map1 8 (fun a => w16 (a * 2^m)) X.
Definition n_vsubw_s8 := map2 8 (fun a b => w16 (s16 a - s8 b)).
Definition n_vmull_s16 := map2 4 (fun a b => w32 (s16 a * s16 b)).
Definition n_vqsubq_s32 := map2 4 (fun a b => w32 (sat (-2147483648) 2147483647 (s32 a - s32 b))).
Definition n_vqmovn_high_s32 (X Y : list Z) : list Z := ngen 8 (fun j => if j <? 4 then lane j X else nl_qmovn_s32 (lane (j-4) Y)).
Definition n_vld1_s32 (W : list Z) : list Z := ngen 2 (fun j => w32 (lane j W)).
Definition n_vld1_u32 (W : list Z) : list Z := ngen 2 (fun j => w32 (lane j W)).
Definition n_vst1_s32 (W : list Z) : list Z := ngen 2 (fun j => s32 (lane j W)).
Definition n_vst1q_s32 (W : list Z) : list Z := ngen 4 (fun j => s32 (lane j W)).
Definition n_vst1_u16 (W : list Z) : list Z := ngen 4 (fun j => w16 (lane j W)).
Definition n_vst1q_u16 (W : list Z) : list Z := ngen 8 (fun j => w16 (lane j W)).
Definition n_vld1_lane_u32 (W X : list Z) (l : Z) : list Z := ngen 2 (fun j => if j =? l then w32 (lane 0 W) else lane j X).
(* component-major tuple: component 0 at 0..1, component 1 at 2..3. *)
Definition n_vld2_lane_u32 (W X : list Z) (l : Z) : list Z := ngen 4 (fun j => if j mod 2 =? l then w32 (lane (j/2) W) else lane j X).
Definition relb_fma_lane := relb_fma_laneq.
Definition n_vfmaq_lane_f32_rel (A B V : list Z) (l : Z) (R : list Z) : Prop := relb_fma_lane A B V l R = true.

(* v1.6.1: tuple component helpers; component k occupies cells 2*k and 2*k+1. *)
Definition n_tuple_get_uint32x2x2_t (X : list Z) (k : Z) : list Z :=
  ngen 2 (fun j => lane (2*k+j) X).
Definition n_tuple_set_uint32x2x2_t (X V : list Z) (k : Z) : list Z :=
  ngen 4 (fun j => if j / 2 =? k then lane (j mod 2) V else lane j X).
Definition n_tuple_set_uint32x2x2_t_mixed (S : list (option Z)) (V : list Z) (k : Z) : list (option Z) :=
  ngen 4 (fun j => if j / 2 =? k then Some (lane (j mod 2) V) else Znth j S None).

(* v1.7.4: AArch64 pairwise widening accumulate, byte multiply, horizontal add. *)
Definition n_vpadalq_s8 (A B : list Z) := ngen 8 (fun j => w16 (lane j A + s8 (lane (2*j) B) + s8 (lane (2*j+1) B))).
Definition n_vpadalq_u8 (A B : list Z) := ngen 8 (fun j => w16 (lane j A + lane (2*j) B + lane (2*j+1) B)).
Definition n_vpadalq_s16 (A B : list Z) := ngen 4 (fun j => w32 (lane j A + s16 (lane (2*j) B) + s16 (lane (2*j+1) B))).
Definition n_vpadalq_u16 (A B : list Z) := ngen 4 (fun j => w32 (lane j A + lane (2*j) B + lane (2*j+1) B)).
Definition n_vmulq_s8 := map2 16 (fun a b => w8 (a*b)).
Definition n_vmulq_u8 := map2 16 (fun a b => w8 (a*b)).
Definition n_vaddvq_s32 (A : list Z) := s32 (w32 (fold_left Z.add (firstn 4 A) 0)).
Definition n_vaddvq_u32 (A : list Z) := w32 (fold_left Z.add (firstn 4 A) 0).

(* v1.7.5: same-width signed-to-unsigned reinterpretation; no numeric conversion. *)
Definition n_vreinterpretq_u16_s16 := map1 8 w16.
