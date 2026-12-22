(* Lane-function contracts for the RVV intrinsics used by xnn_f32_qs8_vcvt_ukernel__rvv_u2v (e32m2 -> i16m1 -> i8mf2,
   active lanes only).  Result lane j (j < vl) = F(input lane j); tail lanes are agnostic (RVV 1.0, any value).
   Float lanes are 32-bit patterns (bits32/of32), i32 lanes are 32-bit patterns in [0, 2^32), i16 lanes 16-bit
   patterns, i8 lanes 8-bit patterns.  Environment premise: frm = RNE (dynamic rounding mode of vfcvt.x.f.v).
   Faithfulness evidence: differential tests against qemu-riscv64 (VLEN 128/256/512), not proof. *)
From Coq Require Import ZArith.
From Flocq.IEEE754 Require Import Binary.
From SimpleC.SL Require Import FloatLib.
From CvtLanes Require Import LaneBase CvtOps.
Local Open Scope Z_scope.

Definition isnan (x : fp32) : bool := Binary.is_nan 24 128 x.
Definition cnan : fp32 := of32 2143289344.   (* 0x7fc00000 *)
Definition signbit (x : fp32) : bool := Z.testbit (bits32 x) 31.

Definition rvv_vfmul_vf (a s : fp32) : fp32 := fp32_mul a s.

(* vfmax.vf / vfmin.vf: IEEE 754-2019 maximumNumber/minimumNumber: a single NaN operand is ignored, both NaN gives the
   canonical NaN, -0 < +0. *)
Definition rvv_vfmax_vf (a s : fp32) : fp32 :=
  if isnan a then (if isnan s then cnan else s)
  else if isnan s then a
  else match fp32_compare a s with
       | Some Datatypes.Lt => s
       | Some Datatypes.Gt => a
       | _ => if signbit a then s else a
       end.
Definition rvv_vfmin_vf (a s : fp32) : fp32 :=
  if isnan a then (if isnan s then cnan else s)
  else if isnan s then a
  else match fp32_compare a s with
       | Some Datatypes.Lt => a
       | Some Datatypes.Gt => s
       | _ => if signbit a then a else s
       end.

(* vfcvt.x.f.v, frm = RNE: round to nearest even, saturating; NaN and +inf give 2^31-1, -inf gives -2^31.
   Result is the 32-bit pattern. *)
Definition rvv_vfcvt_x_f (a : fp32) : Z :=
  if isnan a then 2147483647
  else match a with
       | Binary.B754_infinity _ _ s => if s then 2147483648 else 2147483647
       | _ => (Z.max (-2147483648) (Z.min (f2z_rne a) 2147483647)) mod M32
       end.

(* vadd.vx on i32 lanes: wrapping; the scalar is a signed int *)
Definition rvv_vadd_vx (a s : Z) : Z := (a + s) mod M32.
(* vncvt.x.x.w: keep the low half *)
Definition rvv_vncvt16 (a : Z) : Z := a mod 65536.
Definition rvv_vncvt8 (a : Z) : Z := a mod 256.
(* vse8: store the 8-bit pattern as a signed byte *)
Definition s8 (a : Z) : Z := let m := a mod 256 in if m <? 128 then m else m - 256.
Definition rvv_vse8 (a : Z) : Z := s8 a.
