(* VektoRvv.RvvModel -- unified RVV 1.0 lane model of the shared contract library (supervisor rulings 1, 9, 10-15).
   Register cells are bit patterns of the lane width: u8 in [0,2^8), u16, u32 in [0,2^32); the signed reading of a cell is
   done by the named functions (s8/s16/s32).  float32 lanes are their 32-bit patterns (Z); masks are lists of 0/1.
   Floating point: frm = RNE; every NaN-producing operation returns the RISC-V canonical NaN 0x7fc00000 (RISC-V ISA manual,
   F extension, "NaN Generation and Propagation"; RVV 1.0 section 13: vector FP follows the scalar rules) -- no payload,
   no sign propagation.  fflags are not modelled.  Nothing here uses QCP FloatLib's fp32_add/mul/... (their NaN is 0x7f800001).
   Active lanes of an operation with vector length vl are lanes [0, vl) and are given by the named *_list function
   (length vl); the tail is tail-agnostic and appears in the contracts as an existentially quantified list T.
   Faithfulness evidence for every function: lib/rvv/difftest (real instructions on qemu-riscv64, bit comparison). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary Bits.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------ integers *)
Definition u8 (z : Z) : Z := z mod 256.
Definition u16 (z : Z) : Z := z mod 65536.
Definition u32 (z : Z) : Z := z mod 4294967296.
Definition s8 (z : Z) : Z := let m := z mod 256 in if m <? 128 then m else m - 256.
Definition s16 (z : Z) : Z := let m := z mod 65536 in if m <? 32768 then m else m - 65536.
Definition s32 (z : Z) : Z := let m := z mod 4294967296 in if m <? 2147483648 then m else m - 4294967296.
Definition clampZ (lo hi z : Z) : Z := Z.max lo (Z.min hi z).
Definition b2z (b : bool) : Z := if b then 1 else 0.

(* ------------------------------------------------------------------ binary32 on bit patterns *)
Definition bits32 (x : fp32) : Z := bits_of_fp32 x.
Definition of32 (z : Z) : fp32 := fp32_of_bits z.
Definition cnan_bits : Z := 2143289344.                       (* 0x7fc00000 *)
Definition isnan32 (z : Z) : bool := 2139095040 <? z mod 2147483648.
Definition sign32 (z : Z) : bool := 2147483648 <=? z mod 4294967296.

Definition rv_nan_pl : positive := 4194304%positive.
Lemma rv_nan_pl_valid : Binary.nan_pl 24 rv_nan_pl = true.
Proof. reflexivity. Qed.
Definition rv_nan : fp32 := @Binary.B754_nan 24 128 false rv_nan_pl rv_nan_pl_valid.
Definition rv_nan1 (_ : fp32) : { x : fp32 | Binary.is_nan 24 128 x = true } :=
  exist _ rv_nan (eq_refl : Binary.is_nan 24 128 rv_nan = true).
Definition rv_nan2 (_ _ : fp32) : { x : fp32 | Binary.is_nan 24 128 x = true } :=
  exist _ rv_nan (eq_refl : Binary.is_nan 24 128 rv_nan = true).
Definition rv_nan3 (_ _ _ : fp32) : { x : fp32 | Binary.is_nan 24 128 x = true } :=
  exist _ rv_nan (eq_refl : Binary.is_nan 24 128 rv_nan = true).

Definition rv_fadd (a b : Z) : Z := bits32 (Binary.Bplus 24 128 eq_refl eq_refl rv_nan2 mode_NE (of32 a) (of32 b)).
Definition rv_fsub (a b : Z) : Z := bits32 (Binary.Bminus 24 128 eq_refl eq_refl rv_nan2 mode_NE (of32 a) (of32 b)).
Definition rv_fmul (a b : Z) : Z := bits32 (Binary.Bmult 24 128 eq_refl eq_refl rv_nan2 mode_NE (of32 a) (of32 b)).
Definition rv_fdiv (a b : Z) : Z := bits32 (Binary.Bdiv 24 128 eq_refl eq_refl rv_nan2 mode_NE (of32 a) (of32 b)).
(* fused a*b + c, one rounding *)
Definition rv_ffma (a b c : Z) : Z := bits32 (Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE (of32 a) (of32 b) (of32 c)).
(* fused a*b - c *)
Definition rv_ffms (a b c : Z) : Z :=
  bits32 (Binary.Bfma 24 128 eq_refl eq_refl rv_nan3 mode_NE (of32 a) (of32 b) (Binary.Bopp 24 128 rv_nan1 (of32 c))).

(* ordered a < b: 1, else 0 (also for NaN operands) *)
Definition rv_flt (a b : Z) : Z :=
  match Binary.Bcompare 24 128 (of32 a) (of32 b) with Some Datatypes.Lt => 1 | _ => 0 end.

(* vfmax / vfmin (IEEE 754-2019 maximumNumber / minimumNumber): one NaN operand is ignored, two NaNs give the canonical NaN,
   max(-0,+0) = +0, min(-0,+0) = -0 *)
Definition rv_fmax (a b : Z) : Z :=
  if isnan32 a then (if isnan32 b then cnan_bits else b)
  else if isnan32 b then a
  else match Binary.Bcompare 24 128 (of32 a) (of32 b) with
       | Some Datatypes.Lt => b
       | Some Datatypes.Gt => a
       | _ => if sign32 a then b else a
       end.
Definition rv_fmin (a b : Z) : Z :=
  if isnan32 a then (if isnan32 b then cnan_bits else b)
  else if isnan32 b then a
  else match Binary.Bcompare 24 128 (of32 a) (of32 b) with
       | Some Datatypes.Lt => a
       | Some Datatypes.Gt => b
       | _ => if sign32 a then a else b
       end.

(* float -> int32 conversion, round to nearest even (frm = RNE), saturating; NaN and +Inf give 2^31-1, -Inf gives -2^31 *)
Definition rne_zdiv (z d : Z) : Z :=
  let q := z / d in
  let r := z mod d in
  match Z.compare (2 * r) d with
  | Lt => q
  | Gt => q + 1
  | Eq => if Z.even q then q else q + 1
  end.
Definition f2z_rne (x : fp32) : Z :=
  match x with
  | Binary.B754_finite _ _ s m e _ =>
      let zn := cond_Zopp s (Zpos m) in
      match e with
      | Z0 => zn
      | Zpos k => zn * Z.pow_pos 2 k
      | Zneg k => rne_zdiv zn (Z.pow_pos 2 k)
      end
  | _ => 0
  end.
Definition rv_fcvt_x_f (a : Z) : Z :=       (* result: i32 cell *)
  match of32 a with
  | Binary.B754_nan _ _ _ _ _ => 2147483647
  | Binary.B754_infinity _ _ s => if s then 2147483648 else 2147483647
  | x => u32 (clampZ (-2147483648) 2147483647 (f2z_rne x))
  end.
(* int32 -> float (RNE) *)
Definition rv_fcvt_f_x (a : Z) : Z :=     (* computable: binary_normalize rounds the integer m*2^0 to nearest even; zero is +0 *)
  bits32 (Binary.binary_normalize 24 128 eq_refl eq_refl mode_NE (s32 a) 0 false).

(* ------------------------------------------------------------------ integer lane functions (cells are bit patterns) *)
Definition rv_add32 (a b : Z) : Z := u32 (a + b).
Definition rv_sub32 (a b : Z) : Z := u32 (a - b).
Definition rv_mul32 (a b : Z) : Z := u32 (a * b).
Definition rv_sll32 (a sh : Z) : Z := u32 (Z.shiftl a (sh mod 32)).     (* shift amount: low 5 bits of the scalar *)
Definition rv_and32 (a m : Z) : Z := Z.land a (u32 m).
Definition rv_or32 (a m : Z) : Z := Z.lor a (u32 m).
Definition rv_slt32 (a x : Z) : Z := b2z (s32 a <? s32 x).               (* vmslt.vx, signed *)
Definition rv_sext8_32 (a : Z) : Z := u32 (s8 a).                        (* vsext.vf4 *)
Definition rv_ncvt32_16 (a : Z) : Z := u16 a.                           (* vncvt.x.x.w *)
Definition rv_ncvt16_8 (a : Z) : Z := u8 a.
Definition rv_nclip32_16 (a : Z) : Z := u16 (clampZ (-32768) 32767 (s32 a)).   (* vnclip.wx with shift 0 (any vxrm) *)
Definition rv_nclip16_8 (a : Z) : Z := u8 (clampZ (-128) 127 (s16 a)).
Definition rv_max_s8 (x y : Z) : Z := if s8 x <? s8 y then y else x.      (* vmax.vv: y wins only if strictly greater *)
Definition rv_min_s8 (x y : Z) : Z := if s8 y <? s8 x then y else x.
Definition rv_max_u8 (x y : Z) : Z := if x <? y then y else x.
Definition rv_min_u8 (x y : Z) : Z := if y <? x then y else x.

(* ------------------------------------------------------------------ list level *)
Definition vgen {A : Type} (vl : Z) (g : Z -> A) : list A := map g (Zseq 0 (Z.to_nat vl)).
Definition vmap1 (f : Z -> Z) (vl : Z) (A : list Z) : list Z := vgen vl (fun j => f (Znth j A 0)).
Definition vmap2 (f : Z -> Z -> Z) (vl : Z) (A B : list Z) : list Z := vgen vl (fun j => f (Znth j A 0) (Znth j B 0)).
Definition vmap3 (f : Z -> Z -> Z -> Z) (vl : Z) (A B C : list Z) : list Z :=
  vgen vl (fun j => f (Znth j A 0) (Znth j B 0) (Znth j C 0)).
(* tail undisturbed: lanes >= vl keep the value of the maskedoff operand M *)
Definition vtu2 (f : Z -> Z -> Z) (vl : Z) (M Y : list Z) : list Z :=
  vgen (Zlength M) (fun j => if j <? vl then f (Znth j M 0) (Znth j Y 0) else Znth j M 0).

(* float, vector-vector / vector-scalar (scalar operand = bit pattern) *)
Definition rv_vfadd_vv_list (vl : Z) (A B : list Z) := vmap2 rv_fadd vl A B.
Definition rv_vfsub_vv_list (vl : Z) (A B : list Z) := vmap2 rv_fsub vl A B.
Definition rv_vfmul_vv_list (vl : Z) (A B : list Z) := vmap2 rv_fmul vl A B.
Definition rv_vfdiv_vv_list (vl : Z) (A B : list Z) := vmap2 rv_fdiv vl A B.
Definition rv_vfadd_vf_list (vl : Z) (A : list Z) (s : Z) := vmap1 (fun a => rv_fadd a s) vl A.
Definition rv_vfsub_vf_list (vl : Z) (A : list Z) (s : Z) := vmap1 (fun a => rv_fsub a s) vl A.      (* a - s *)
Definition rv_vfrsub_vf_list (vl : Z) (A : list Z) (s : Z) := vmap1 (fun a => rv_fsub s a) vl A.     (* s - a *)
Definition rv_vfmul_vf_list (vl : Z) (A : list Z) (s : Z) := vmap1 (fun a => rv_fmul a s) vl A.
Definition rv_vfmax_vf_list (vl : Z) (A : list Z) (s : Z) := vmap1 (fun a => rv_fmax a s) vl A.
Definition rv_vfmin_vf_list (vl : Z) (A : list Z) (s : Z) := vmap1 (fun a => rv_fmin a s) vl A.
Definition rv_vfmax_vv_tu_list (vl : Z) (M Y : list Z) := vtu2 rv_fmax vl M Y.
(* fused multiply-add, vd D, vs2 A, vs1 B / scalar s:  vfmacc: s*A + D, B*A + D ; vfmadd: D*s + A, D*B + A... (see below) *)
Definition rv_vfmacc_vf_list (vl : Z) (D A : list Z) (s : Z) := vmap2 (fun d a => rv_ffma s a d) vl D A.   (* vd = f*vs2 + vd *)
Definition rv_vfmacc_vv_list (vl : Z) (D A B : list Z) := vmap3 (fun d a b => rv_ffma a b d) vl D A B.    (* vd = vs1*vs2 + vd; A = vs1, B = vs2 *)
Definition rv_vfmadd_vf_list (vl : Z) (D A : list Z) (s : Z) := vmap2 (fun d a => rv_ffma d s a) vl D A.   (* vd = vd*f + vs2 *)
Definition rv_vfmadd_vv_list (vl : Z) (D A B : list Z) := vmap3 (fun d a b => rv_ffma d a b) vl D A B.    (* vd = vd*vs1 + vs2; A = vs1, B = vs2 *)
Definition rv_vfmsub_vf_list (vl : Z) (D A : list Z) (s : Z) := vmap2 (fun d a => rv_ffms d s a) vl D A.   (* vd = vd*f - vs2 *)
(* conversions *)
Definition rv_vfcvt_x_f_list (vl : Z) (A : list Z) := vmap1 rv_fcvt_x_f vl A.
Definition rv_vfcvt_f_x_list (vl : Z) (A : list Z) := vmap1 rv_fcvt_f_x vl A.
(* compare (mask lanes 0/1) *)
Definition rv_vmflt_vf_list (vl : Z) (A : list Z) (s : Z) := vmap1 (fun a => rv_flt a s) vl A.
Definition rv_vmslt_vx_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => rv_slt32 a x) vl A.
(* merge: lane = M[j] != 0 ? B[j] / s : A[j] *)
Definition rv_vmerge_vvm_list (vl : Z) (A B M : list Z) := vmap3 (fun a b m => if m =? 0 then a else b) vl A B M.
Definition rv_vfmerge_vfm_list (vl : Z) (A : list Z) (s : Z) (M : list Z) := vmap2 (fun a m => if m =? 0 then a else s) vl A M.
(* moves / permutes *)
Definition rv_vfmv_v_f_list (vl s : Z) : list Z := vgen vl (fun _ => s).
Definition rv_vfslide1up_vf_list (vl : Z) (A : list Z) (s : Z) : list Z :=
  vgen vl (fun j => if j =? 0 then s else Znth (j - 1) A 0).
Definition rv_vrgather_vv_list (N vl : Z) (A I : list Z) : list Z :=
  vgen vl (fun j => let i := Znth j I 0 in if i <? N then Znth i A 0 else 0).
Definition rv_vreinterpret (A : list Z) : list Z := A.        (* whole register, bit pattern unchanged *)
(* integer *)
Definition rv_vadd_vv_u32_list (vl : Z) (A B : list Z) := vmap2 rv_add32 vl A B.
Definition rv_vadd_vx_i32_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => rv_add32 a x) vl A.
Definition rv_vsub_vx_i32_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => rv_sub32 a x) vl A.
Definition rv_vmul_vv_i32_list (vl : Z) (A B : list Z) := vmap2 rv_mul32 vl A B.
Definition rv_vsll_vx_u32_list (vl : Z) (A : list Z) (sh : Z) := vmap1 (fun a => rv_sll32 a sh) vl A.
Definition rv_vand_vx_u32_list (vl : Z) (A : list Z) (m : Z) := vmap1 (fun a => rv_and32 a m) vl A.
Definition rv_vor_vx_u32_list (vl : Z) (A : list Z) (m : Z) := vmap1 (fun a => rv_or32 a m) vl A.
Definition rv_vsext_vf4_list (vl : Z) (A : list Z) := vmap1 rv_sext8_32 vl A.
Definition rv_vncvt_32_16_list (vl : Z) (A : list Z) := vmap1 rv_ncvt32_16 vl A.
Definition rv_vncvt_16_8_list (vl : Z) (A : list Z) := vmap1 rv_ncvt16_8 vl A.
Definition rv_vnclip_32_16_list (vl : Z) (A : list Z) := vmap1 rv_nclip32_16 vl A.
Definition rv_vnclip_16_8_list (vl : Z) (A : list Z) := vmap1 rv_nclip16_8 vl A.
Definition rv_vmax_s8_tu_list (vl : Z) (M Y : list Z) := vtu2 rv_max_s8 vl M Y.
Definition rv_vmin_s8_tu_list (vl : Z) (M Y : list Z) := vtu2 rv_min_s8 vl M Y.
Definition rv_vmax_u8_tu_list (vl : Z) (M Y : list Z) := vtu2 rv_max_u8 vl M Y.
Definition rv_vmin_u8_tu_list (vl : Z) (M Y : list Z) := vtu2 rv_min_u8 vl M Y.
(* reductions: element 0 of the destination = fold over the scalar element and V[0..vl) *)
Definition rv_vredmax_s8_val (vl : Z) (V : list Z) (init : Z) : Z := fold_left rv_max_s8 (sublist 0 vl V) init.
Definition rv_vredmin_s8_val (vl : Z) (V : list Z) (init : Z) : Z := fold_left rv_min_s8 (sublist 0 vl V) init.
Definition rv_vredmax_u8_val (vl : Z) (V : list Z) (init : Z) : Z := fold_left rv_max_u8 (sublist 0 vl V) init.
Definition rv_vredmin_u8_val (vl : Z) (V : list Z) (init : Z) : Z := fold_left rv_min_u8 (sublist 0 vl V) init.
Definition rv_vfredmax_val (vl : Z) (V : list Z) (init : Z) : Z := fold_left rv_fmax (sublist 0 vl V) init.
(* scalar reads of element 0 (C scalar type of the intrinsic) *)
Definition rv_vmv_x_s_s8 (V : list Z) : Z := s8 (Znth 0 V 0).
Definition rv_vmv_x_s_u8 (V : list Z) : Z := u8 (Znth 0 V 0).

(* memory: register cell <-> memory element *)
Definition rv_vle_s8_list (vl : Z) (L : list Z) := vgen vl (fun j => u8 (Znth j L 0)).     (* CharArray (signed) memory *)
Definition rv_vle_u8_list (vl : Z) (L : list Z) := vgen vl (fun j => Znth j L 0).          (* UCharArray memory *)
Definition rv_vle_f32_list (vl : Z) (L : list fp32) := vgen vl (fun j => bits32 (Znth j L (of32 0))).   (* FloatArray memory *)
Definition rv_vse_s8_list (vl : Z) (V : list Z) : list Z := vgen vl (fun j => s8 (Znth j V 0)).
Definition rv_vse_u8_list (vl : Z) (V : list Z) : list Z := vgen vl (fun j => Znth j V 0).
Definition rv_vse_f32_list (vl : Z) (V : list Z) : list fp32 := vgen vl (fun j => of32 (Znth j V 0)).
Definition rv_vluxei8_list (vl : Z) (TB X : list Z) : list Z := vgen vl (fun j => Znth (Znth j X 0) TB 0).

(* ------------------------------------------------------------------ v1.1 additions (E1 requests c01/c02; RVV 1.0 spec text in comments) *)
(* vsll.vx on e8: the shift amount is the low log2(SEW) = 3 bits of the scalar; result mod 2^8 *)
Definition rv_sll8 (a sh : Z) : Z := u8 (Z.shiftl a (sh mod 8)).
(* vand.vx on e8: the scalar is truncated (sign-irrelevant) to SEW = 8 bits *)
Definition rv_and8 (a m : Z) : Z := Z.land a (u8 m).
(* vwmul.vx (e8 -> e16): signed 8-bit lane times the scalar taken as signed 8 bits, exact product (fits in 16 bits), cell u16 *)
Definition rv_wmul8_16 (a x : Z) : Z := u16 (s8 a * s8 x).
(* vwadd.wv (e32 wide + e16 narrow -> e32): wide lane plus the sign-extended narrow lane, mod 2^32 *)
Definition rv_wadd32_16 (a b : Z) : Z := u32 (a + s16 b).
(* vsra.vx on e32: arithmetic shift right by the low 5 bits of the scalar *)
Definition rv_sra32 (a sh : Z) : Z := u32 (Z.shiftr (s32 a) (sh mod 32)).

Definition rv_vle_s32_list (vl : Z) (L : list Z) : list Z := vgen vl (fun j => u32 (Znth j L 0)).     (* IntArray (signed int) memory *)
Definition rv_vmul_vx_i32_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => rv_mul32 a x) vl A.
Definition rv_vsll_vx_i8_list (vl : Z) (A : list Z) (sh : Z) := vmap1 (fun a => rv_sll8 a sh) vl A.
Definition rv_vand_vx_i8_list (vl : Z) (A : list Z) (m : Z) := vmap1 (fun a => rv_and8 a m) vl A.
Definition rv_vwmul_vx_i8_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => rv_wmul8_16 a x) vl A.
Definition rv_vwadd_wv_i32_list (vl : Z) (A B : list Z) := vmap2 rv_wadd32_16 vl A B.
Definition rv_vsra_vx_i32_list (vl : Z) (A : list Z) (sh : Z) := vmap1 (fun a => rv_sra32 a sh) vl A.

(* ---- v1.1, batch 2 (E1 requests c03, c04, c05, c07; c06 has no request but its kernel needs the same family) ---- *)
(* vmsge.vx: signed a >= x (the scalar read as signed 32 bits), mask lane 0/1 *)
Definition rv_sge32 (a x : Z) : Z := b2z (s32 x <=? s32 a).
(* vmfgt.vv a b = vmflt.vv b a (the assembler pseudo-instruction swaps the operands): ordered compare, false if either is NaN *)
Definition rv_fgt (a b : Z) : Z := rv_flt b a.
Definition rv_vmsge_vx_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => rv_sge32 a x) vl A.
Definition rv_vmfgt_vv_list (vl : Z) (A B : list Z) := vmap2 rv_fgt vl A B.
(* vmand.mm on the one-lane-per-element mask model: lane = both lanes set *)
Definition rv_vmand_list (vl : Z) (A B : list Z) := vmap2 (fun a b => b2z (negb (a =? 0) && negb (b =? 0))) vl A B.
(* vid.v: lane j is j *)
Definition rv_vid_list (vl : Z) : list Z := vgen vl (fun j => u32 j).
(* vfslide1down.vf: vd[i] = vs2[i+1] for i < vl-1, vd[vl-1] = f (vl = 0: nothing is written) *)
Definition rv_vfslide1down_vf_list (vl : Z) (A : list Z) (s : Z) : list Z :=
  vgen vl (fun j => if j =? vl - 1 then s else Znth (j + 1) A 0).
Definition rv_vfmax_vv_list (vl : Z) (A B : list Z) := vmap2 rv_fmax vl A B.
Definition rv_vfmin_vv_list (vl : Z) (A B : list Z) := vmap2 rv_fmin vl A B.
(* vmv.v.x on e32: the scalar (a 32-bit value) in every active lane *)
Definition rv_vmv_v_x_u32_list (vl x : Z) : list Z := vgen vl (fun _ => u32 x).
(* vmerge.vxm: lane = mask != 0 ? scalar : A[j] *)
Definition rv_vmerge_vxm_list (vl : Z) (A : list Z) (x : Z) (M : list Z) := vmap2 (fun a m => if m =? 0 then a else u32 x) vl A M.
Definition rv_vse_u32_list (vl : Z) (V : list Z) : list Z := vgen vl (fun j => Znth j V 0).     (* UIntArray memory *)

(* ---- v1.3: unsigned 32-bit load (UIntArray memory); vreinterpret f32m8 <-> u32m8 reuse rv_vreinterpret (identity on cells) ---- *)
Definition rv_vle_u32_list (vl : Z) (L : list Z) : list Z := vgen vl (fun j => Znth j L 0).

(* ---- v1.2: NaN detection (E1 NaN-propagation repair variants) ---- *)
(* vmfeq.vv: quiet equality: 1 iff both operands are numbers and equal (+0 = -0); a NaN operand gives 0 (and, for a signaling NaN, the invalid flag,
   which is not modelled) *)
Definition rv_feq (a b : Z) : Z :=
  match Binary.Bcompare 24 128 (of32 a) (of32 b) with Some Datatypes.Eq => 1 | _ => 0 end.
(* vmfne.vv: the negation of vmfeq.vv: 1 iff a NaN operand or the numbers differ; vmfne(x, x) is exactly isnan(x) *)
Definition rv_fne (a b : Z) : Z := 1 - rv_feq a b.
Definition rv_vmfeq_vv_list (vl : Z) (A B : list Z) := vmap2 rv_feq vl A B.
Definition rv_vmfne_vv_list (vl : Z) (A B : list Z) := vmap2 rv_fne vl A B.

(* segment load vlseg6e32.v (nf = 6, e32, LMUL 1): the tuple is the flat cell array [comp 0 (N lanes); comp 1; ...; comp 5];
   component k, active lane j (j < vl) is the float at memory index 6*j + k; the N - vl tail lanes of every component are
   tail-agnostic and given by T (length 6*(N - vl), component k takes T[k*(N-vl), (k+1)*(N-vl))) *)
Definition rv_vlseg6_comp (vl k : Z) (L : list fp32) : list Z := vgen vl (fun j => bits32 (Znth (6 * j + k) L (of32 0))).
Definition rv_vlseg6_list (N vl : Z) (L : list fp32) (T : list Z) : list Z :=
  rv_vlseg6_comp vl 0 L ++ sublist 0 (N - vl) T ++
  rv_vlseg6_comp vl 1 L ++ sublist (N - vl) (2 * (N - vl)) T ++
  rv_vlseg6_comp vl 2 L ++ sublist (2 * (N - vl)) (3 * (N - vl)) T ++
  rv_vlseg6_comp vl 3 L ++ sublist (3 * (N - vl)) (4 * (N - vl)) T ++
  rv_vlseg6_comp vl 4 L ++ sublist (4 * (N - vl)) (5 * (N - vl)) T ++
  rv_vlseg6_comp vl 5 L ++ sublist (5 * (N - vl)) (6 * (N - vl)) T.
(* vget.v: component k of a tuple (N lanes per component) *)
Definition rv_vget_list (N k : Z) (T : list Z) : list Z := sublist (k * N) ((k + 1) * N) T.

(* ------------------------------------------------------------------ vsetvl (RVV 1.0 section 6.3) *)
(* three-section relation, N = VLMAX; the specification form is deterministic and parameterised by a function vf of the AVL
   (the vl of a given hardware thread depends only on AVL and vtype); vf is a universally quantified parameter, never an axiom *)
Definition vsetvl_rel (N avl vl : Z) : Prop :=
  (avl <= N /\ vl = avl) \/
  (N < avl /\ avl < 2 * N /\ avl <= 2 * vl /\ vl <= N) \/
  (2 * N <= avl /\ vl = N).
Definition vsl_ok (N : Z) (vf : Z -> Z) : Prop := forall a, 0 < a -> vsetvl_rel N a (vf a).
Definition vsl_app (vf : Z -> Z) (a : Z) : Z := vf a.

Lemma vsetvl_rel_bounds : forall N avl vl, 0 < N -> 0 < avl -> vsetvl_rel N avl vl -> 1 <= vl /\ vl <= avl /\ vl <= N.
Proof. intros N avl vl HN Ha H. unfold vsetvl_rel in H. lia. Qed.
(* the relational contract is a corollary of the deterministic one *)
Lemma vsetvl_rel_of_vsl : forall N vf a, vsl_ok N vf -> 0 < a -> vsetvl_rel N a (vsl_app vf a).
Proof. intros N vf a H Ha. exact (H a Ha). Qed.
Lemma vsl_ok_bounds : forall N vf a, 0 < N -> vsl_ok N vf -> 0 < a -> 1 <= vf a /\ vf a <= a /\ vf a <= N.
Proof. intros N vf a HN Hv Ha. eapply vsetvl_rel_bounds; eauto. Qed.

(* decidable form of vsetvl_rel (used by the differential tests) *)
Definition vsetvl_relb (N avl vl : Z) : bool :=
  ((avl <=? N) && (vl =? avl)) ||
  ((N <? avl) && (avl <? 2 * N) && (avl <=? 2 * vl) && (vl <=? N)) ||
  ((2 * N <=? avl) && (vl =? N)).
Lemma vsetvl_relb_sound : forall N avl vl, vsetvl_relb N avl vl = true -> vsetvl_rel N avl vl.
Proof.
  intros N avl vl H. unfold vsetvl_relb in H. unfold vsetvl_rel.
  rewrite !Bool.orb_true_iff, !Bool.andb_true_iff in H.
  rewrite ?Z.leb_le, ?Z.eqb_eq, ?Z.ltb_lt in H. lia.
Qed.

(* ------------------------------------------------------------------ length lemmas (contract satisfiability) *)
Lemma Zlength_vgen : forall {A : Type} vl (g : Z -> A), 0 <= vl -> Zlength (vgen vl g) = vl.
Proof.
  intros A vl g H. unfold vgen. rewrite Zlength_correct, length_map, Zseq_length. lia.
Qed.

Lemma Znth_vgen : forall {A : Type} vl (g : Z -> A) j d, 0 <= j < vl -> Znth j (vgen vl g) d = g j.
Proof.
  intros A vl g j d H. unfold vgen, Znth.
  assert (Hl : (Z.to_nat j < length (map g (Zseq 0 (Z.to_nat vl))))%nat)
    by (rewrite length_map, Zseq_length; lia).
  rewrite (nth_indep _ d (g 0) Hl).
  rewrite (map_nth g (Zseq 0 (Z.to_nat vl)) 0 (Z.to_nat j)).
  rewrite Zseq_nth by lia. f_equal. lia.
Qed.

Ltac len_tac := intros; unfold vmap1, vmap2, vmap3; apply Zlength_vgen; lia.

Lemma Zlength_vmap1 : forall f vl A, 0 <= vl -> Zlength (vmap1 f vl A) = vl. Proof. len_tac. Qed.
Lemma Zlength_vmap2 : forall f vl A B, 0 <= vl -> Zlength (vmap2 f vl A B) = vl. Proof. len_tac. Qed.
Lemma Zlength_vmap3 : forall f vl A B C, 0 <= vl -> Zlength (vmap3 f vl A B C) = vl. Proof. len_tac. Qed.
Lemma Zlength_vtu2 : forall f vl M Y, Zlength (vtu2 f vl M Y) = Zlength M.
Proof. intros. unfold vtu2. apply Zlength_vgen. apply Zlength_nonneg. Qed.
Lemma Zlength_vfmv : forall vl s, 0 <= vl -> Zlength (rv_vfmv_v_f_list vl s) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vfslide1up : forall vl A s, 0 <= vl -> Zlength (rv_vfslide1up_vf_list vl A s) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vrgather : forall N vl A I, 0 <= vl -> Zlength (rv_vrgather_vv_list N vl A I) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vle_s8 : forall vl L, 0 <= vl -> Zlength (rv_vle_s8_list vl L) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vle_u8 : forall vl L, 0 <= vl -> Zlength (rv_vle_u8_list vl L) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vle_f32 : forall vl L, 0 <= vl -> Zlength (rv_vle_f32_list vl L) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vse_s8 : forall vl V, 0 <= vl -> Zlength (rv_vse_s8_list vl V) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vse_u8 : forall vl V, 0 <= vl -> Zlength (rv_vse_u8_list vl V) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vse_f32 : forall vl V, 0 <= vl -> Zlength (rv_vse_f32_list vl V) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vluxei8 : forall vl TB X, 0 <= vl -> Zlength (rv_vluxei8_list vl TB X) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vreinterpret : forall A, Zlength (rv_vreinterpret A) = Zlength A. Proof. reflexivity. Qed.

(* the cell-range facts every contract relies on: lane results stay in the cell domain *)
Lemma u8_range : forall z, 0 <= u8 z < 256. Proof. intros. unfold u8. apply Z.mod_pos_bound; lia. Qed.
Lemma u16_range : forall z, 0 <= u16 z < 65536. Proof. intros. unfold u16. apply Z.mod_pos_bound; lia. Qed.
Lemma u32_range : forall z, 0 <= u32 z < 4294967296. Proof. intros. unfold u32. apply Z.mod_pos_bound; lia. Qed.
Lemma bits32_range : forall x, 0 <= bits32 x < 4294967296.
Proof.
  intros x. pose proof (bits_of_float_value_range x (bits_of_fp32 x) eq_refl) as H.
  unfold bits32. unfold Int.max_unsigned in H. simpl in H. lia.
Qed.

(* ------------------------------------------------------------------ v1.1 additions: length lemmas (contract satisfiability) and meaning checks *)
Lemma Zlength_vle_s32 : forall vl L, 0 <= vl -> Zlength (rv_vle_s32_list vl L) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vmul_vx_i32 : forall vl A x, 0 <= vl -> Zlength (rv_vmul_vx_i32_list vl A x) = vl. Proof. intros. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vsll_vx_i8 : forall vl A x, 0 <= vl -> Zlength (rv_vsll_vx_i8_list vl A x) = vl. Proof. intros. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vand_vx_i8 : forall vl A x, 0 <= vl -> Zlength (rv_vand_vx_i8_list vl A x) = vl. Proof. intros. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vwmul_vx_i8 : forall vl A x, 0 <= vl -> Zlength (rv_vwmul_vx_i8_list vl A x) = vl. Proof. intros. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vwadd_wv_i32 : forall vl A B, 0 <= vl -> Zlength (rv_vwadd_wv_i32_list vl A B) = vl. Proof. intros. apply Zlength_vmap2; lia. Qed.
Lemma Zlength_vsra_vx_i32 : forall vl A x, 0 <= vl -> Zlength (rv_vsra_vx_i32_list vl A x) = vl. Proof. intros. apply Zlength_vmap1; lia. Qed.

Lemma s8_range : forall z, -128 <= s8 z <= 127.
Proof. intros. unfold s8. pose proof (Z.mod_pos_bound z 256 ltac:(lia)). destruct (z mod 256 <? 128) eqn:E; [apply Z.ltb_lt in E|apply Z.ltb_ge in E]; lia. Qed.
Lemma s16_u16_small : forall a, -32768 <= a < 32768 -> s16 (u16 a) = a.
Proof.
  intros a H. unfold s16, u16. rewrite Z.mod_mod by lia.
  destruct (Z_lt_dec a 0).
  - assert (E : a mod 65536 = a + 65536).
    { rewrite <- (Z.mod_add a 1 65536) by lia. apply Z.mod_small. lia. }
    rewrite E. destruct (a + 65536 <? 32768) eqn:C; [apply Z.ltb_lt in C; lia | lia].
  - rewrite Z.mod_small by lia. destruct (a <? 32768) eqn:C; [reflexivity | apply Z.ltb_ge in C; lia].
Qed.
(* vwmul.vx: the cell is the EXACT signed product of the two signed bytes *)
Lemma rv_wmul8_16_exact : forall a x, s16 (rv_wmul8_16 a x) = s8 a * s8 x.
Proof.
  intros a x. unfold rv_wmul8_16. apply s16_u16_small.
  pose proof (s8_range a). pose proof (s8_range x). nia.
Qed.
(* vwadd.wv: wide lane (read as signed) plus the signed narrow lane, reduced mod 2^32 *)
Lemma rv_wadd32_16_signed : forall a b, rv_wadd32_16 a b = u32 (s32 a + s16 b).
Proof.
  intros a b. unfold rv_wadd32_16, s32, u32.
  destruct (a mod 4294967296 <? 2147483648) eqn:E.
  - rewrite Zplus_mod_idemp_l. reflexivity.
  - replace (a mod 4294967296 - 4294967296 + s16 b) with (a mod 4294967296 + s16 b + (-1) * 4294967296) by lia.
    rewrite Z.mod_add by lia. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.
(* vsra.vx: floor division of the signed lane by 2^(sh mod 32) *)
Lemma rv_sra32_floor : forall a sh, rv_sra32 a sh = u32 (s32 a / 2 ^ (sh mod 32)).
Proof.
  intros a sh. unfold rv_sra32. rewrite Z.shiftr_div_pow2. reflexivity.
  apply Z.mod_pos_bound. lia.
Qed.
(* vsll.vx on bytes: multiplication by 2^(sh mod 8) mod 2^8 *)
Lemma rv_sll8_mul : forall a sh, rv_sll8 a sh = u8 (a * 2 ^ (sh mod 8)).
Proof.
  intros a sh. unfold rv_sll8. rewrite Z.shiftl_mul_pow2. reflexivity.
  apply Z.mod_pos_bound. lia.
Qed.

(* batch 2: length lemmas *)
Lemma Zlength_vmsge_vx : forall vl A x, 0 <= vl -> Zlength (rv_vmsge_vx_list vl A x) = vl. Proof. intros. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vmfgt_vv : forall vl A B, 0 <= vl -> Zlength (rv_vmfgt_vv_list vl A B) = vl. Proof. intros. apply Zlength_vmap2; lia. Qed.
Lemma Zlength_vmand : forall vl A B, 0 <= vl -> Zlength (rv_vmand_list vl A B) = vl. Proof. intros. apply Zlength_vmap2; lia. Qed.
Lemma Zlength_vid : forall vl, 0 <= vl -> Zlength (rv_vid_list vl) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vfslide1down : forall vl A s, 0 <= vl -> Zlength (rv_vfslide1down_vf_list vl A s) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vfmax_vv : forall vl A B, 0 <= vl -> Zlength (rv_vfmax_vv_list vl A B) = vl. Proof. intros. apply Zlength_vmap2; lia. Qed.
Lemma Zlength_vfmin_vv : forall vl A B, 0 <= vl -> Zlength (rv_vfmin_vv_list vl A B) = vl. Proof. intros. apply Zlength_vmap2; lia. Qed.
Lemma Zlength_vmv_v_x : forall vl x, 0 <= vl -> Zlength (rv_vmv_v_x_u32_list vl x) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vmerge_vxm : forall vl A x M, 0 <= vl -> Zlength (rv_vmerge_vxm_list vl A x M) = vl. Proof. intros. apply Zlength_vmap2; lia. Qed.
Lemma Zlength_vse_u32 : forall vl V, 0 <= vl -> Zlength (rv_vse_u32_list vl V) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.

Lemma Zlength_sublist_Z : forall {A : Type} (l : list A) lo hi, 0 <= lo <= hi -> hi <= Zlength l -> Zlength (sublist lo hi l) = hi - lo.
Proof.
  intros A l lo hi [H1 H2] H3. unfold sublist. rewrite Zlength_correct, List.length_skipn, List.length_firstn.
  rewrite Zlength_correct in H3. lia.
Qed.
Lemma Zlength_vlseg6_comp : forall vl k L, 0 <= vl -> Zlength (rv_vlseg6_comp vl k L) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.
(* the tuple has exactly 6 components of N cells: the contract's Ensure is satisfiable *)
Lemma Zlength_vlseg6 : forall N vl L T, 0 <= vl <= N -> Zlength T = 6 * (N - vl) -> Zlength (rv_vlseg6_list N vl L T) = 6 * N.
Proof.
  intros N vl L T [H1 H2] HT. unfold rv_vlseg6_list. rewrite !Zlength_app.
  rewrite !Zlength_vlseg6_comp by lia.
  rewrite !Zlength_sublist_Z by lia. lia.
Qed.
Lemma Zlength_vget : forall N k T, 0 <= k -> 0 <= N -> (k + 1) * N <= Zlength T -> Zlength (rv_vget_list N k T) = N.
Proof. intros N k T Hk HN HT. unfold rv_vget_list. rewrite Zlength_sublist_Z by nia. nia. Qed.

(* meaning checks *)
Lemma rv_sge32_lt : forall a x, rv_sge32 a x = 1 - rv_slt32 a x.
Proof. intros. unfold rv_sge32, rv_slt32, b2z. destruct (s32 x <=? s32 a) eqn:E; destruct (s32 a <? s32 x) eqn:F; try reflexivity; (apply Z.leb_le in E || apply Z.leb_gt in E); (apply Z.ltb_lt in F || apply Z.ltb_ge in F); lia. Qed.
Lemma rv_fgt_swap : forall a b, rv_fgt a b = rv_flt b a. Proof. reflexivity. Qed.

(* v1.3 *)
Lemma Zlength_vle_u32 : forall vl L, 0 <= vl -> Zlength (rv_vle_u32_list vl L) = vl. Proof. intros. apply Zlength_vgen; lia. Qed.

(* v1.2 *)
Lemma Zlength_vmfeq_vv : forall vl A B, 0 <= vl -> Zlength (rv_vmfeq_vv_list vl A B) = vl. Proof. intros. apply Zlength_vmap2; lia. Qed.
Lemma Zlength_vmfne_vv : forall vl A B, 0 <= vl -> Zlength (rv_vmfne_vv_list vl A B) = vl. Proof. intros. apply Zlength_vmap2; lia. Qed.
Lemma rv_feq_01 : forall a b, rv_feq a b = 0 \/ rv_feq a b = 1.
Proof. intros. unfold rv_feq. destruct (Binary.Bcompare 24 128 (of32 a) (of32 b)) as [[| |]|]; auto. Qed.
Lemma rv_fne_01 : forall a b, rv_fne a b = 0 \/ rv_fne a b = 1.
Proof. intros. unfold rv_fne. destruct (rv_feq_01 a b) as [H|H]; rewrite H; auto. Qed.

(* v1.6. RVV 1.0 sections 3.9, 7.5/7.8, 11, 12.3/12.5, 13.
   Rounding uses the infinite precision signed quotient and nonnegative remainder;
   vxrm 0=RNU, 1=RNE, 2=RDN, 3=ROD. vxsat/fflags are not observed. *)
Definition rv_round (x d rm : Z) : Z :=
  let den := 2 ^ d in let q := x / den in let r := x mod den in
  if d =? 0 then x else
  if rm =? 0 then q + b2z (den <=? 2*r) else
  if rm =? 1 then rne_zdiv x den else
  if rm =? 2 then q else q + b2z ((negb (r =? 0)) && Z.even q).
Definition rv_clip32_16 (a sh rm : Z) : Z := u16 (clampZ (-32768) 32767 (rv_round (s32 a) (sh mod 32) rm)).
Definition rv_clip16_8 (a sh rm : Z) : Z := u8 (clampZ (-128) 127 (rv_round (s16 a) (sh mod 16) rm)).
Definition rv_clipu16_8 (a sh rm : Z) : Z := u8 (clampZ 0 255 (rv_round (u16 a) (sh mod 16) rm)).
Definition rv_smul16 (a b rm : Z) : Z := u16 (clampZ (-32768) 32767 (rv_round (s16 a * s16 b) 15 rm)).
Definition rv_fcvt_x_f16 (a : Z) : Z :=
  match of32 a with
  | Binary.B754_nan _ _ _ _ _ => 32767
  | Binary.B754_infinity _ _ s => if s then 32768 else 32767
  | x => u16 (clampZ (-32768) 32767 (f2z_rne x))
  end.
Definition rv_vnclip_32_16_general_list (vl : Z) (A : list Z) (sh rm : Z) := vmap1 (fun a => rv_clip32_16 a sh rm) vl A.
Definition rv_vnclip_16_8_general_list (vl : Z) (A : list Z) (sh rm : Z) := vmap1 (fun a => rv_clip16_8 a sh rm) vl A.
Definition rv_vnclipu_16_8_general_list (vl : Z) (A : list Z) (sh rm : Z) := vmap1 (fun a => rv_clipu16_8 a sh rm) vl A.
Definition rv_vsmul16_vv_list (vl : Z) (A B : list Z) (rm : Z) := vmap2 (fun a b => rv_smul16 a b rm) vl A B.
Definition rv_vsmul16_vx_list (vl : Z) (A : list Z) (x rm : Z) := vmap1 (fun a => rv_smul16 a x rm) vl A.
Definition rv_vfncvt_x_f_16_list (vl : Z) (A : list Z) := vmap1 rv_fcvt_x_f16 vl A.
Definition rv_vadd_vv_u16_list (vl : Z) (A B : list Z) := vmap2 (fun a b => u16 (a+b)) vl A B.
Definition rv_vand_vx_u16_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => Z.land a (u16 x)) vl A.
Definition rv_vfabs_list (vl : Z) (A : list Z) := vmap1 (fun a => Z.land a 2147483647) vl A.
Definition rv_vmadd32_list (vl : Z) (A B : list Z) (x : Z) := vmap2 (fun a b => u32 (a*x+b)) vl A B.
Definition rv_vmacc32_list (vl : Z) (A B : list Z) (x : Z) := vmap2 (fun a b => u32 (a+x*b)) vl A B.
Definition rv_vmax_s8_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => u8 (Z.max (s8 a) (s8 x))) vl A.
Definition rv_vmin_s8_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => u8 (Z.min (s8 a) (s8 x))) vl A.
Definition rv_vmax_u8_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => Z.max (u8 a) (u8 x)) vl A.
Definition rv_vmin_u8_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => Z.min (u8 a) (u8 x)) vl A.
Definition rv_vmax_u32_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => Z.max (u32 a) (u32 x)) vl A.
Definition rv_vmerge_vxm16_list (vl : Z) (A : list Z) (x : Z) (M : list Z) := vmap2 (fun a m => if m =? 0 then a else u16 x) vl A M.
Definition rv_vmsgt_s8_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => b2z (s8 x <? s8 a)) vl A.
Definition rv_vmsle_s32_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => b2z (s32 a <=? s32 x)) vl A.
Definition rv_vmv_v_x_u16_list (vl x : Z) := vgen vl (fun _ => u16 x).
Definition rv_vnsra_32_16_list (vl : Z) (A : list Z) (sh : Z) := vmap1 (fun a => u16 (Z.shiftr (s32 a) (sh mod 32))) vl A.
Definition rv_vnsrl_32_16_list (vl : Z) (A : list Z) (sh : Z) := vmap1 (fun a => u16 (Z.shiftr (u32 a) (sh mod 32))) vl A.
Definition rv_vor_vv_u16_list (vl : Z) (A B : list Z) := vmap2 Z.lor vl A B.
Definition rv_vsadd16_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => u16 (clampZ (-32768) 32767 (s16 a+s16 x))) vl A.
Definition rv_vsadd8_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => u8 (clampZ (-128) 127 (s8 a+s8 x))) vl A.
Definition rv_vse_u16_list (vl : Z) (V : list Z) := vgen vl (fun j => Znth j V 0).
Definition rv_vse_s32_list (vl : Z) (V : list Z) := vgen vl (fun j => s32 (Znth j V 0)).
Definition rv_vsll16_list (vl : Z) (A : list Z) (sh : Z) := vmap1 (fun a => u16 (Z.shiftl a (sh mod 16))) vl A.
Definition rv_vwadd_wv_i16_list (vl : Z) (A B : list Z) := vmap2 (fun a b => u16 (a + s8 b)) vl A B.
Definition rv_vwaddu8_16_list (vl : Z) (A B : list Z) := vmap2 (fun a b => u16 (u8 a + u8 b)) vl A B.
Definition rv_vwaddu32_16_list (vl : Z) (A B : list Z) := vmap2 (fun a b => u32 (a + u16 b)) vl A B.
Definition rv_vwmul16_32_list (vl : Z) (A B : list Z) := vmap2 (fun a b => u32 (s16 a * s16 b)) vl A B.
Definition rv_vwsub8_16_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => u16 (s8 a - s8 x)) vl A.
Definition rv_vzext8_list (vl : Z) (A : list Z) := vmap1 u8 vl A.
Definition rv_vzext16_list (vl : Z) (A : list Z) := vmap1 u16 vl A.
Definition rv_vmax_s16_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => u16 (Z.max (s16 a) (s16 x))) vl A.
Definition rv_vrsub16_list (vl : Z) (A : list Z) (x : Z) := vmap1 (fun a => u16 (x-a)) vl A.
(* _mu: tail agnostic, masked-off active lanes undisturbed. A is both maskedoff and sign-source (c14). *)
Definition rv_vfsgnj_mu_list (vl : Z) (M A B : list Z) :=
  vmap3 (fun m a b => if m =? 0 then a else Z.lor (Z.land b 2147483647) (Z.land a 2147483648)) vl M A B.
(* Stride is a SIGNED BYTE offset. Byte decoding permits zero, negative and unaligned strides; Require owns the full readable window.
   The tuple is component-major. Undefined tail input T is separate for each component. *)
Definition rv_mem_byte (L : list Z) (k : Z) : Z := u8 (Z.shiftr (Znth (k / 4) L 0) (8*(k mod 4))).
Definition rv_mem_u32 (L : list Z) (k : Z) : Z :=
  rv_mem_byte L k + 256 * rv_mem_byte L (k+1) + 65536 * rv_mem_byte L (k+2) + 16777216 * rv_mem_byte L (k+3).
Definition rv_strided_tuple (nf N vl k stride : Z) (L T : list Z) : list Z :=
  vgen (nf*N) (fun j => if j mod N <? vl then rv_mem_u32 L (k + (j mod N)*stride + 4*(j/N))
                         else Znth ((j/N)*(N-vl) + j mod N-vl) T 0).
Definition rv_vset_list (N k : Z) (A B : list Z) : list Z :=
  vgen (Zlength A) (fun j => if (k*N <=? j) && (j <? (k+1)*N) then Znth (j-k*N) B 0 else Znth j A 0).
Definition rv_vsseg_list (nf N vl : Z) (A : list Z) : list Z :=
  vgen (nf*vl) (fun j => Znth ((j mod nf)*N+j/nf) A 0).
Definition rv_vundefined (T : list Z) : list Z := T.

Lemma Zlength_rv_vnclip_32_16_general_list : forall vl A sh rm, 0 <= vl -> Zlength (rv_vnclip_32_16_general_list vl A sh rm) = vl.
Proof. intros. unfold rv_vnclip_32_16_general_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vnclip_16_8_general_list : forall vl A sh rm, 0 <= vl -> Zlength (rv_vnclip_16_8_general_list vl A sh rm) = vl.
Proof. intros. unfold rv_vnclip_16_8_general_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vnclipu_16_8_general_list : forall vl A sh rm, 0 <= vl -> Zlength (rv_vnclipu_16_8_general_list vl A sh rm) = vl.
Proof. intros. unfold rv_vnclipu_16_8_general_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vsmul16_vv_list : forall vl A B rm, 0 <= vl -> Zlength (rv_vsmul16_vv_list vl A B rm) = vl.
Proof. intros. unfold rv_vsmul16_vv_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vsmul16_vx_list : forall vl A x rm, 0 <= vl -> Zlength (rv_vsmul16_vx_list vl A x rm) = vl.
Proof. intros. unfold rv_vsmul16_vx_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vfncvt_x_f_16_list : forall vl A, 0 <= vl -> Zlength (rv_vfncvt_x_f_16_list vl A) = vl.
Proof. intros. unfold rv_vfncvt_x_f_16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vadd_vv_u16_list : forall vl A B, 0 <= vl -> Zlength (rv_vadd_vv_u16_list vl A B) = vl.
Proof. intros. unfold rv_vadd_vv_u16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vand_vx_u16_list : forall vl A x, 0 <= vl -> Zlength (rv_vand_vx_u16_list vl A x) = vl.
Proof. intros. unfold rv_vand_vx_u16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vfabs_list : forall vl A, 0 <= vl -> Zlength (rv_vfabs_list vl A) = vl.
Proof. intros. unfold rv_vfabs_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vmadd32_list : forall vl A B x, 0 <= vl -> Zlength (rv_vmadd32_list vl A B x) = vl.
Proof. intros. unfold rv_vmadd32_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vmacc32_list : forall vl A B x, 0 <= vl -> Zlength (rv_vmacc32_list vl A B x) = vl.
Proof. intros. unfold rv_vmacc32_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vmax_s8_list : forall vl A x, 0 <= vl -> Zlength (rv_vmax_s8_list vl A x) = vl.
Proof. intros. unfold rv_vmax_s8_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vmin_s8_list : forall vl A x, 0 <= vl -> Zlength (rv_vmin_s8_list vl A x) = vl.
Proof. intros. unfold rv_vmin_s8_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vmax_u8_list : forall vl A x, 0 <= vl -> Zlength (rv_vmax_u8_list vl A x) = vl.
Proof. intros. unfold rv_vmax_u8_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vmin_u8_list : forall vl A x, 0 <= vl -> Zlength (rv_vmin_u8_list vl A x) = vl.
Proof. intros. unfold rv_vmin_u8_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vmax_u32_list : forall vl A x, 0 <= vl -> Zlength (rv_vmax_u32_list vl A x) = vl.
Proof. intros. unfold rv_vmax_u32_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vmerge_vxm16_list : forall vl A x M, 0 <= vl -> Zlength (rv_vmerge_vxm16_list vl A x M) = vl.
Proof. intros. unfold rv_vmerge_vxm16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vmsgt_s8_list : forall vl A x, 0 <= vl -> Zlength (rv_vmsgt_s8_list vl A x) = vl.
Proof. intros. unfold rv_vmsgt_s8_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vmsle_s32_list : forall vl A x, 0 <= vl -> Zlength (rv_vmsle_s32_list vl A x) = vl.
Proof. intros. unfold rv_vmsle_s32_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vmv_v_x_u16_list : forall vl x, 0 <= vl -> Zlength (rv_vmv_v_x_u16_list vl x) = vl.
Proof. intros. unfold rv_vmv_v_x_u16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vnsra_32_16_list : forall vl A sh, 0 <= vl -> Zlength (rv_vnsra_32_16_list vl A sh) = vl.
Proof. intros. unfold rv_vnsra_32_16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vnsrl_32_16_list : forall vl A sh, 0 <= vl -> Zlength (rv_vnsrl_32_16_list vl A sh) = vl.
Proof. intros. unfold rv_vnsrl_32_16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vor_vv_u16_list : forall vl A B, 0 <= vl -> Zlength (rv_vor_vv_u16_list vl A B) = vl.
Proof. intros. unfold rv_vor_vv_u16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vsadd16_list : forall vl A x, 0 <= vl -> Zlength (rv_vsadd16_list vl A x) = vl.
Proof. intros. unfold rv_vsadd16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vsadd8_list : forall vl A x, 0 <= vl -> Zlength (rv_vsadd8_list vl A x) = vl.
Proof. intros. unfold rv_vsadd8_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vse_u16_list : forall vl V, 0 <= vl -> Zlength (rv_vse_u16_list vl V) = vl.
Proof. intros. unfold rv_vse_u16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vse_s32_list : forall vl V, 0 <= vl -> Zlength (rv_vse_s32_list vl V) = vl.
Proof. intros. unfold rv_vse_s32_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vsll16_list : forall vl A sh, 0 <= vl -> Zlength (rv_vsll16_list vl A sh) = vl.
Proof. intros. unfold rv_vsll16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vwadd_wv_i16_list : forall vl A B, 0 <= vl -> Zlength (rv_vwadd_wv_i16_list vl A B) = vl.
Proof. intros. unfold rv_vwadd_wv_i16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vwaddu8_16_list : forall vl A B, 0 <= vl -> Zlength (rv_vwaddu8_16_list vl A B) = vl.
Proof. intros. unfold rv_vwaddu8_16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vwaddu32_16_list : forall vl A B, 0 <= vl -> Zlength (rv_vwaddu32_16_list vl A B) = vl.
Proof. intros. unfold rv_vwaddu32_16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vwmul16_32_list : forall vl A B, 0 <= vl -> Zlength (rv_vwmul16_32_list vl A B) = vl.
Proof. intros. unfold rv_vwmul16_32_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vwsub8_16_list : forall vl A x, 0 <= vl -> Zlength (rv_vwsub8_16_list vl A x) = vl.
Proof. intros. unfold rv_vwsub8_16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vzext8_list : forall vl A, 0 <= vl -> Zlength (rv_vzext8_list vl A) = vl.
Proof. intros. unfold rv_vzext8_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vzext16_list : forall vl A, 0 <= vl -> Zlength (rv_vzext16_list vl A) = vl.
Proof. intros. unfold rv_vzext16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vmax_s16_list : forall vl A x, 0 <= vl -> Zlength (rv_vmax_s16_list vl A x) = vl.
Proof. intros. unfold rv_vmax_s16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vrsub16_list : forall vl A x, 0 <= vl -> Zlength (rv_vrsub16_list vl A x) = vl.
Proof. intros. unfold rv_vrsub16_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_rv_vfsgnj_mu_list : forall vl M A B, 0 <= vl -> Zlength (rv_vfsgnj_mu_list vl M A B) = vl.
Proof. intros. unfold rv_vfsgnj_mu_list; first [apply Zlength_vmap1 | apply Zlength_vmap2 | apply Zlength_vmap3 | apply Zlength_vgen]; lia. Qed.

Lemma Zlength_strided_tuple : forall nf N vl k stride L T, 0 <= nf*N -> Zlength (rv_strided_tuple nf N vl k stride L T) = nf*N.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vset : forall N k A B, Zlength (rv_vset_list N k A B) = Zlength A.
Proof. intros. apply Zlength_vgen. apply Zlength_nonneg. Qed.
Lemma Zlength_vsseg : forall nf N vl A, 0 <= nf*vl -> Zlength (rv_vsseg_list nf N vl A) = nf*vl.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma rv_round_zero : forall x rm, rv_round x 0 rm = x. Proof. reflexivity. Qed.
Lemma rv_vundefined_identity : forall T, rv_vundefined T = T. Proof. reflexivity. Qed.

Definition rv_stride_last (vl stride : Z) : Z := Z.max 0 (vl-1) * stride.
Definition rv_stride_width (nf vl : Z) : Z := 4*nf*Z.min 1 vl.

Lemma rv_stride_zero : forall s, rv_stride_last 0 s = 0.
Proof. intros. unfold rv_stride_last. simpl. lia. Qed.
Lemma rv_stride_width_zero : forall nf, rv_stride_width nf 0 = 0.
Proof. intros. unfold rv_stride_width. simpl. lia. Qed.
Lemma rv_stride_width_positive : forall nf vl, 0 < vl -> rv_stride_width nf vl = 4*nf.
Proof. intros. unfold rv_stride_width. rewrite Z.min_l by lia. lia. Qed.
Lemma rv_clip32_16_shift0 : forall a rm, rv_clip32_16 a 0 rm = rv_nclip32_16 a.
Proof. reflexivity. Qed.
Lemma rv_clip16_8_shift0 : forall a rm, rv_clip16_8 a 0 rm = rv_nclip16_8 a.
Proof. reflexivity. Qed.
Lemma rv_vnclip32_shift0 : forall vl A rm, rv_vnclip_32_16_general_list vl A 0 rm = rv_vnclip_32_16_list vl A.
Proof. reflexivity. Qed.
Lemma rv_vnclip16_shift0 : forall vl A rm, rv_vnclip_16_8_general_list vl A 0 rm = rv_vnclip_16_8_list vl A.
Proof. reflexivity. Qed.
Lemma rv_vset_lane : forall N k A B j, 0 <= j < Zlength A ->
  Znth j (rv_vset_list N k A B) 0 =
  if (k*N <=? j) && (j <? (k+1)*N) then Znth (j-k*N) B 0 else Znth j A 0.
Proof. intros. unfold rv_vset_list, rv_strided_tuple, rv_vsseg_list. rewrite Znth_vgen by lia. reflexivity. Qed.
Lemma rv_strided_lane : forall nf N vl k stride L T j, 0 <= j < nf*N ->
  Znth j (rv_strided_tuple nf N vl k stride L T) 0 =
    if j mod N <? vl then rv_mem_u32 L (k+(j mod N)*stride+4*(j/N))
    else Znth ((j/N)*(N-vl)+j mod N-vl) T 0.
Proof. intros. unfold rv_vset_list, rv_strided_tuple, rv_vsseg_list. rewrite Znth_vgen by lia. reflexivity. Qed.
Lemma rv_vsseg_lane : forall nf N vl A j, 0 <= j < nf*vl ->
  Znth j (rv_vsseg_list nf N vl A) 0 = Znth ((j mod nf)*N+j/nf) A 0.
Proof. intros. unfold rv_vset_list, rv_strided_tuple, rv_vsseg_list. rewrite Znth_vgen by lia. reflexivity. Qed.

(* v1.6.2: model the implementation-defined GCC/Clang LP64 unsigned64 ->
   ptrdiff_t conversion by two's-complement decoding. No C signed cast is
   needed by the unsigned-entry QCP contracts. This policy is NOT a claim
   about all conforming ISO C implementations. *)
Definition rv_decode_ustride (z : Z) : Z :=
  let bits := z mod 18446744073709551616 in
  if bits <? 9223372036854775808 then bits else bits - 18446744073709551616.
Definition rv_ustrided_tuple (nf N vl k ustride : Z) (L T : list Z) : list Z :=
  rv_strided_tuple nf N vl k (rv_decode_ustride ustride) L T.
Lemma rv_decode_ustride_range : forall z,
  -9223372036854775808 <= rv_decode_ustride z < 9223372036854775808.
Proof.
  intros z. unfold rv_decode_ustride.
  pose proof (Z.mod_pos_bound z 18446744073709551616 ltac:(lia)).
  destruct (z mod 18446744073709551616 <? 9223372036854775808) eqn:E;
    [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
Qed.
Lemma rv_decode_ustride_low : forall z, 0 <= z < 9223372036854775808 -> rv_decode_ustride z = z.
Proof.
  intros z H. unfold rv_decode_ustride. rewrite Z.mod_small by lia.
  destruct (z <? 9223372036854775808) eqn:E; [reflexivity|apply Z.ltb_ge in E; lia].
Qed.
Lemma rv_decode_ustride_high : forall z, 9223372036854775808 <= z < 18446744073709551616 ->
  rv_decode_ustride z = z - 18446744073709551616.
Proof.
  intros z H. unfold rv_decode_ustride. rewrite Z.mod_small by lia.
  destruct (z <? 9223372036854775808) eqn:E; [apply Z.ltb_lt in E; lia|reflexivity].
Qed.
Lemma rv_decode_ustride_roundtrip : forall z, -9223372036854775808 <= z < 9223372036854775808 ->
  rv_decode_ustride (z mod 18446744073709551616) = z.
Proof.
  intros z H. destruct (Z_lt_dec z 0) as [Hneg|Hpos].
  - assert (E : z mod 18446744073709551616 = z + 18446744073709551616).
    { rewrite <- (Z.mod_add z 1 18446744073709551616) by lia. apply Z.mod_small. lia. }
    rewrite E, rv_decode_ustride_high by lia. lia.
  - rewrite Z.mod_small by lia. apply rv_decode_ustride_low; lia.
Qed.
Lemma rv_ustrided_tuple_compat : forall nf N vl k z L T,
  rv_ustrided_tuple nf N vl k z L T = rv_strided_tuple nf N vl k (rv_decode_ustride z) L T.
Proof. reflexivity. Qed.
Lemma Zlength_ustrided_tuple : forall nf N vl k z L T, 0 <= nf*N ->
  Zlength (rv_ustrided_tuple nf N vl k z L T) = nf*N.
Proof. intros. apply Zlength_strided_tuple; lia. Qed.

(* v1.6.3. Constant-stride stores are unordered. At a byte touched by several
   lanes this relation conservatively permits any active writer's byte; it does
   not invent a lane order or impose a disjointness precondition. For disjoint
   writes (e.g. stride=8), every written byte has exactly one possible value.
   Untouched bytes are preserved exactly. No inactive lane is consulted. *)
Definition rv_vsse32_hits (vl k stride p : Z) : list Z :=
  filter (fun j => (k+j*stride <=? p) && (p <? k+j*stride+4)) (Zseq 0 (Z.to_nat vl)).
Definition rv_vsse32_byte (vl k stride : Z) (A L T : list Z) (p : Z) : bool :=
  match rv_vsse32_hits vl k stride p with
  | nil => rv_mem_byte T p =? rv_mem_byte L p
  | hits => existsb (fun j => rv_mem_byte T p =?
       u8 (Z.shiftr (Znth j A 0) (8*(p-k-j*stride)))) hits
  end.
Definition rv_vsse32_check (vl k stride : Z) (A L T : list Z) : bool :=
  (Zlength T =? Zlength L) &&
  forallb (rv_vsse32_byte vl k stride A L T) (Zseq 0 (Z.to_nat (4*Zlength L))).
Definition rv_vsse32_ok (vl k stride : Z) (A L T : list Z) : Prop :=
  rv_vsse32_check vl k stride A L T = true.
Definition rv_uvsse32_ok (vl k stride : Z) (A L T : list Z) : Prop :=
  rv_vsse32_ok vl k (rv_decode_ustride stride) A L T.
Lemma rv_vsse32_length : forall vl k s A L T, rv_vsse32_ok vl k s A L T -> Zlength T = Zlength L.
Proof. intros vl k s A L T H. unfold rv_vsse32_ok, rv_vsse32_check in H.
  apply andb_true_iff in H as [H _]. apply Z.eqb_eq; exact H. Qed.
Lemma rv_vsse32_checked_byte : forall vl k s A L T p,
  rv_vsse32_ok vl k s A L T -> In p (Zseq 0 (Z.to_nat (4*Zlength L))) ->
  rv_vsse32_byte vl k s A L T p = true.
Proof. intros vl k s A L T p H Hin. unfold rv_vsse32_ok, rv_vsse32_check in H.
  apply andb_true_iff in H as [_ H]. rewrite forallb_forall in H. apply H; exact Hin. Qed.
Lemma rv_vsse32_frame_byte : forall vl k s A L T p,
  rv_vsse32_ok vl k s A L T -> In p (Zseq 0 (Z.to_nat (4*Zlength L))) ->
  rv_vsse32_hits vl k s p = nil -> rv_mem_byte T p = rv_mem_byte L p.
Proof. intros vl k s A L T p H Hin E.
  pose proof (rv_vsse32_checked_byte vl k s A L T p H Hin) as B.
  unfold rv_vsse32_byte in B. rewrite E in B. apply Z.eqb_eq; exact B. Qed.
Lemma rv_vsse32_unique_byte : forall vl k s A L T p j,
  rv_vsse32_ok vl k s A L T -> In p (Zseq 0 (Z.to_nat (4*Zlength L))) ->
  rv_vsse32_hits vl k s p = [j] ->
  rv_mem_byte T p = u8 (Z.shiftr (Znth j A 0) (8*(p-k-j*s))).
Proof. intros vl k s A L T p j H Hin E.
  pose proof (rv_vsse32_checked_byte vl k s A L T p H Hin) as B.
  unfold rv_vsse32_byte in B. rewrite E in B. simpl in B.
  rewrite orb_false_r in B. apply Z.eqb_eq; exact B. Qed.
Lemma rv_uvsse32_compat : forall vl k s A L T,
  rv_uvsse32_ok vl k s A L T <-> rv_vsse32_ok vl k (rv_decode_ustride s) A L T.
Proof. reflexivity. Qed.

(* v1.6.6: non-overlapping active 4-byte destinations; byte stride may be negative.
   The caller proves this condition. There is no condition on inactive memory. *)
Definition rv_sparse_disjoint (vl stride : Z) : Prop :=
  forall i j, 0 <= i < vl -> 0 <= j < vl -> i <> j ->
    stride*i+4 <= stride*j \/ stride*j+4 <= stride*i.
Lemma rv_sparse_disjoint_zero : forall s, rv_sparse_disjoint 0 s.
Proof. unfold rv_sparse_disjoint; intros; lia. Qed.
Lemma rv_sparse_disjoint_stride8 : forall vl, rv_sparse_disjoint vl 8.
Proof. unfold rv_sparse_disjoint; intros; lia. Qed.
Lemma rv_sparse_disjoint_stride_bound : forall vl s,
  4 <= s \/ s <= -4 -> rv_sparse_disjoint vl s.
Proof. unfold rv_sparse_disjoint; intros; nia. Qed.

(* Aligned-word observation view for sparse-store tests. None denotes a cell
   whose initialization state is unknown; it is never read by the C harness.
   The provider itself owns only active cells (RvvArray), not this window. *)
Definition rv_sparse_hit (vl k s q : Z) : option Z :=
  find (fun j => q =? k+s*j) (Zseq 0 (Z.to_nat vl)).
Definition rv_sparse_cell (vl k s : Z) (A : list Z)
    (before : Z -> option Z) (q : Z) : option Z :=
  match rv_sparse_hit vl k s q with
  | Some j => Some (Znth j (rv_vse_u32_list vl A) 0)
  | None => before q
  end.
Definition rv_sparse_observe (vl k s : Z) (A : list Z)
    (L : list (option Z)) : list (option Z) :=
  map (fun i => rv_sparse_cell vl k s A (fun q => Znth (q/4) L None) (4*i))
      (Zseq 0 (Z.to_nat (Zlength L))).
Lemma rv_sparse_cell_frame : forall vl k s A before q,
  rv_sparse_hit vl k s q = None ->
  rv_sparse_cell vl k s A before q = before q.
Proof. intros; unfold rv_sparse_cell; rewrite H; reflexivity. Qed.
Lemma rv_sparse_cell_written : forall vl k s A before q j,
  rv_sparse_hit vl k s q = Some j ->
  rv_sparse_cell vl k s A before q = Some (Znth j (rv_vse_u32_list vl A) 0).
Proof. intros; unfold rv_sparse_cell; rewrite H; reflexivity. Qed.
Lemma rv_sparse_cell_zero : forall k s A before q,
  rv_sparse_cell 0 k s A before q = before q.
Proof. reflexivity. Qed.
Lemma rv_sparse_hit_outside : forall vl k s q,
  (forall j, In j (Zseq 0 (Z.to_nat vl)) -> q <> k+s*j) ->
  rv_sparse_hit vl k s q = None.
Proof.
  intros vl k s q H. unfold rv_sparse_hit.
  assert (G : forall js : list Z,
    (forall j, In j js -> q <> k+s*j) ->
    find (fun j => q =? k+s*j) js = None).
  { induction js as [|j js IH]; intros Hj; [reflexivity|].
    simpl. assert (E : (q =? k+s*j) = false).
    { apply Z.eqb_neq. apply Hj. left; reflexivity. }
    rewrite E. apply IH. intros; apply Hj. right; assumption. }
  apply G; exact H.
Qed.

(* ------------------------------------------------------------------ v1.7.0 additions (append-only; everything above is byte-identical to v1.6.6) *)
(* vmax.vv / vmaxu.vv on 8-bit lanes (tail agnostic; the active prefix is defined here) *)
Definition rv_vmax_vv_s8_list (vl : Z) (A B : list Z) := vmap2 rv_max_s8 vl A B.
Definition rv_vmax_vv_u8_list (vl : Z) (A B : list Z) := vmap2 rv_max_u8 vl A B.
(* vreinterpret u32 register -> u8 register (whole register, little endian): lane 4*i+j is byte j of u32 lane i *)
Definition rv_bytes_of_u32 (w : Z) : list Z := [u8 w; u8 (w / 256); u8 (w / 65536); u8 (w / 16777216)].
Definition rv_vreinterpret_u32_u8 (A : list Z) : list Z := flat_map rv_bytes_of_u32 A.
Lemma Zlength_rv_vreinterpret_u32_u8 : forall A, Zlength (rv_vreinterpret_u32_u8 A) = 4 * Zlength A.
Proof.
  intros A. unfold rv_vreinterpret_u32_u8. induction A as [|a A IH]; [reflexivity|].
  simpl flat_map. rewrite !Zlength_cons, IH. lia.
Qed.

(* ---- v1.7.0: element-width generic strided / segment access (SEW 8, 16, 64 at LMUL 1) and related definitions.
   Memory is a list of cells of C bytes (C = element bytes for typed arrays UCharArray / UShortArray / UInt64Array, C = 1 for the
   byte-memory flavour); byte p of memory is byte (p mod C) of cell (p / C), little endian.  Stride and offsets are BYTE quantities as
   in the u32m2 family above (zero, negative and unaligned strides allowed; the Require owns the readable window). *)
Definition rv_mem_byteC (C : Z) (L : list Z) (p : Z) : Z := u8 (Z.shiftr (Znth (p / C) L 0) (8 * (p mod C))).
Definition rv_le_bytes (bs : list Z) : Z := fold_right (fun b acc => b + 256 * acc) 0 bs.
Definition rv_mem_elemC (C E : Z) (L : list Z) (p : Z) : Z :=
  rv_le_bytes (map (fun i => rv_mem_byteC C L (p + i)) (Zseq 0 (Z.to_nat E))).
Definition rv_stride_widthE (E nf vl : Z) : Z := E * nf * Z.min 1 vl.
(* tuple, component-major; lane i < vl of component f = E-byte element at byte offset k + i*stride + E*f; lanes >= vl are taken from T *)
Definition rv_strided_tupleG (C E nf N vl k stride : Z) (L T : list Z) : list Z :=
  vgen (nf*N) (fun j => if j mod N <? vl then rv_mem_elemC C E L (k + (j mod N)*stride + E*(j/N))
                         else Znth ((j/N)*(N-vl) + j mod N - vl) T 0).
Definition rv_ustrided_tupleG (C E nf N vl k ustride : Z) (L T : list Z) : list Z :=
  rv_strided_tupleG C E nf N vl k (rv_decode_ustride ustride) L T.
Lemma Zlength_strided_tupleG : forall C E nf N vl k stride L T, 0 <= nf*N -> Zlength (rv_strided_tupleG C E nf N vl k stride L T) = nf*N.
Proof. intros. unfold rv_strided_tupleG, vgen. rewrite Zlength_correct, length_map, Zseq_length. lia. Qed.
(* the generic function is the old u32 one for 4-byte elements over u32 cells *)
Lemma rv_mem_elemC_u32 : forall L p, rv_mem_elemC 4 4 L p = rv_mem_u32 L p.
Proof.
  intros. unfold rv_mem_elemC, rv_mem_u32, rv_mem_byteC, rv_mem_byte, rv_le_bytes.
  change (Zseq 0 (Z.to_nat 4)) with [0; 1; 2; 3]. cbn [map fold_right].
  replace (p + 0) with p by lia. lia.
Qed.
Lemma rv_strided_tupleG_u32 : forall nf N vl k s L T, rv_strided_tupleG 4 4 nf N vl k s L T = rv_strided_tuple nf N vl k s L T.
Proof. intros. unfold rv_strided_tupleG, rv_strided_tuple, vgen. apply map_ext. intros j. rewrite rv_mem_elemC_u32. reflexivity. Qed.
(* byte-memory store of E-byte lanes (vse16 / vse64 into UCharArray memory): byte q is byte (q mod E) of lane q / E *)
Definition rv_vse_bytes_list (E vl : Z) (V : list Z) : list Z := vgen (E*vl) (fun q => u8 (Znth (q / E) V 0 / 256 ^ (q mod E))).
Definition rv_vse_u64_list (vl : Z) (V : list Z) := vgen vl (fun j => Znth j V 0).
Definition rv_vmv_v_x_u8_list (vl x : Z) := vgen vl (fun _ => u8 x).
(* vle8.v with tail undisturbed (policy tu): lanes < vl from memory, every other lane of the register is the maskedoff lane *)
Definition rv_vle_u8_tu_list (vl : Z) (M L : list Z) : list Z :=
  vgen (Zlength M) (fun j => if j <? vl then Znth j L 0 else Znth j M 0).
Lemma Zlength_rv_vle_u8_tu_list : forall vl M L, 0 <= Zlength M -> Zlength (rv_vle_u8_tu_list vl M L) = Zlength M.
Proof. intros. unfold rv_vle_u8_tu_list, vgen. rewrite Zlength_correct, length_map, Zseq_length. lia. Qed.

(* strided segment store with slices of w bytes: result memory of a store of V (slice i = V[w*i .. w*i+w)) at byte offset k + s*i over memory L
   (slices pairwise disjoint; every other byte keeps its value).  This is the memory view of the rv_sliced_full resource of RvvArray.v. *)
Definition rv_sliced_write (w s k vl : Z) (V L : list Z) : list Z :=
  vgen (Zlength L) (fun p => match find (fun i => (k + s*i <=? p) && (p <? k + s*i + w)) (Zseq 0 (Z.to_nat vl)) with
                             | Some i => Znth (w*i + (p - k - s*i)) V 0
                             | None => Znth p L 0
                             end).

(* v1.7.4 additions. RVV 1.0 sections 6.3, 13.6, 14, 15. RNE, vstart=0. *)
Definition rv_fsqrt (a : Z) : Z :=
  bits32 (Binary.Bsqrt 24 128 eq_refl eq_refl rv_nan1 mode_NE (of32 a)).
Definition rv_vfsqrt_list (vl : Z) (A : list Z) := vmap1 rv_fsqrt vl A.
Definition rv_vfmul_mu_list (vl : Z) (M A : list Z) (s : Z) :=
  vgen vl (fun j => if Znth j M 0 =? 0 then Znth j A 0 else rv_fmul (Znth j A 0) s).
Definition rv_vwadd16_tu_list (vl : Z) (A B : list Z) := vtu2 (fun a b => u16 (a + s8 b)) vl A B.
Definition rv_vwaddu16_8_list (vl : Z) (A B : list Z) := vmap2 (fun a b => u16 (a + u8 b)) vl A B.
Definition rv_vwaddu_vx16_list (vl : Z) (A : list Z) (s : Z) := vmap1 (fun a => u16 (u8 a + u8 s)) vl A.
Definition rv_vwsubu8_16_list (vl : Z) (A : list Z) (s : Z) := vmap1 (fun a => u16 (u8 a - u8 s)) vl A.
Definition rv_vfwcvt_f_x_list (vl : Z) (A : list Z) :=
  vmap1 (fun a => bits32 (Binary.binary_normalize 24 128 eq_refl eq_refl mode_NE (s16 a) 0 false)) vl A.
Definition rv_vredsum_val (vl : Z) (A : list Z) (s : Z) := fold_left rv_add32 (sublist 0 vl A) s.
Definition rv_vwredsumu_val (vl : Z) (A : list Z) (s : Z) := fold_left (fun s a => u32 (s + u16 a)) (sublist 0 vl A) s.
Definition rv_vmv_x_s_s32 (A : list Z) := s32 (Znth 0 A 0).
Definition rv_vmv_x_s_u32 (A : list Z) := u32 (Znth 0 A 0).
(* This extension does not change vsl_ok, which constrained positive AVL only. *)
Definition vsl0_ok (N : Z) (vf : Z -> Z) : Prop := vsl_ok N vf /\ vf 0 = 0.
Lemma vsl0_positive : forall N vf, vsl0_ok N vf -> vsl_ok N vf.
Proof. intros N vf [H _]. exact H. Qed.
Lemma vsl0_zero : forall N vf, vsl0_ok N vf -> vsl_app vf 0 = 0.
Proof. intros N vf [_ H]. exact H. Qed.
Lemma vsl0_bounds : forall N vf a, 0 < N -> vsl0_ok N vf -> 0 <= a ->
  0 <= vsl_app vf a /\ vsl_app vf a <= a /\ vsl_app vf a <= N.
Proof. intros N vf a HN [H Hz] Ha. destruct (Z.eq_dec a 0); subst.
 - unfold vsl_app. rewrite Hz. lia.
 - pose proof (vsl_ok_bounds N vf a HN H ltac:(lia)). unfold vsl_app. lia.
Qed.
Lemma Zlength_vfsqrt : forall vl A, 0 <= vl -> Zlength (rv_vfsqrt_list vl A) = vl.
Proof. intros. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vfmul_mu : forall vl M A s, 0 <= vl -> Zlength (rv_vfmul_mu_list vl M A s) = vl.
Proof. intros. apply Zlength_vgen; lia. Qed.
Lemma Zlength_vwadd16_tu : forall vl A B, Zlength (rv_vwadd16_tu_list vl A B) = Zlength A.
Proof. intros. unfold rv_vwadd16_tu_list, vtu2. apply Zlength_vgen, Zlength_nonneg. Qed.
Lemma Zlength_vwaddu16_8 : forall vl A B, 0 <= vl -> Zlength (rv_vwaddu16_8_list vl A B) = vl.
Proof. intros. apply Zlength_vmap2; lia. Qed.
Lemma Zlength_vwaddu_vx16 : forall vl A s, 0 <= vl -> Zlength (rv_vwaddu_vx16_list vl A s) = vl.
Proof. intros. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vwsubu8_16 : forall vl A s, 0 <= vl -> Zlength (rv_vwsubu8_16_list vl A s) = vl.
Proof. intros. apply Zlength_vmap1; lia. Qed.
Lemma Zlength_vfwcvt_f_x : forall vl A, 0 <= vl -> Zlength (rv_vfwcvt_f_x_list vl A) = vl.
Proof. intros. apply Zlength_vmap1; lia. Qed.
Lemma vredsum_zero : forall A s, rv_vredsum_val 0 A s = s.
Proof. reflexivity. Qed.
Lemma vwredsumu_zero : forall A s, rv_vwredsumu_val 0 A s = s.
Proof. reflexivity. Qed.

Lemma vsl0_nonempty : forall N, 0 < N -> vsl0_ok N (fun a => Z.min a N).
Proof.
 intros N HN. split.
 - intros a Ha. unfold vsetvl_rel. destruct (Z_le_dec a N).
   + left. rewrite Z.min_l by lia. auto.
   + right. rewrite Z.min_r by lia. destruct (Z_lt_dec a (2*N)); [left|right]; lia.
 - apply Z.min_l. lia.
Qed.
