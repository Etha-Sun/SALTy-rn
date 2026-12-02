(* Lane-function contracts for the AArch64 NEON intrinsics used by xnn_f32_qs8_vcvt_ukernel__neonv8_u32.
   Environment premises: AArch64, FPCR.RMode = RN, FPCR.FZ = 0 (vmulq_f32 honours FPCR; vcvtnq is fixed round-to-nearest-even).
   vcvtnq_s32_f32: NaN -> 0, +-inf and out-of-range saturate to INT32_MAX / INT32_MIN (FCVTNS).
   vqmovn_s32 / vqaddq_s16 / vqmovn_s16: signed saturating narrow / add / narrow.
   Lanes are signed integers (Z); float lanes are binary32 values.  Faithfulness evidence: differential tests vs qemu-aarch64. *)
From Coq Require Import ZArith List.
From Flocq.IEEE754 Require Import Binary.
From SimpleC.SL Require Import FloatLib.
From CvtLanes Require Import LaneBase CvtOps.
Local Open Scope Z_scope.

Definition sat (lo hi z : Z) : Z := Z.max lo (Z.min z hi).

Definition neon_vmulq_f32 (a s : fp32) : fp32 := fp32_mul a s.

Definition neon_vcvtnq_s32_f32 (a : fp32) : Z :=
  match a with
  | Binary.B754_infinity _ _ s => if s then -2147483648 else 2147483647
  | _ => sat (-2147483648) 2147483647 (f2z_rne a)
  end.

Definition neon_vqmovn_s32 (z : Z) : Z := sat (-32768) 32767 z.
Definition neon_vqaddq_s16 (a b : Z) : Z := sat (-32768) 32767 (a + b).
Definition neon_vqmovn_s16 (z : Z) : Z := sat (-128) 127 z.

(* Whole-lane function of the NEON kernel (all three code paths apply the same per-lane chain):
   y = x*scale; i = vcvtn(y); i16 = qmovn(i); i16 = qadd(i16, zp); i8 = qmovn(i16). *)
Definition cvt_neon_lane (zp : Z) (sc x : fp32) : Z :=
  neon_vqmovn_s16 (neon_vqaddq_s16 (neon_vqmovn_s32 (neon_vcvtnq_s32_f32 (neon_vmulq_f32 x sc))) zp).

Definition cvt_neon_list (zp : Z) (sc : fp32) (A : list fp32) : list Z := map (cvt_neon_lane zp sc) A.
