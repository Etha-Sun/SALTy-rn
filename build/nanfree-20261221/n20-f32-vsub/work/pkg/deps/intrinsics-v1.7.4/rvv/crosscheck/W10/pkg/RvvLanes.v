(* Lane-function contracts for the RVV intrinsics used by
   xnn_f32_vsigmoid_ukernel__rvv_rr2_p5_div_u2v (e32, active lanes only).
   Result lane j (j < vl) = F(input lanes j); tail lanes are agnostic and are not read by the kernel.
   Masks are booleans per lane.  Integer lanes are 32-bit patterns (u32) or signed (i32 via s32).
   Faithfulness evidence: differential tests against qemu-riscv64 (VLEN 128/256/512), not proof. *)
From Coq Require Import ZArith.
From SimpleC.SL Require Import FloatLib.
From SigLanes Require Import LaneBase.
Local Open Scope Z_scope.

(* vfadd.vv, vfadd.vf, vfsub.vf, vfmul.vv, vfmul.vf, vfdiv.vv; vfrsub.vf computes scalar - vector *)
Definition rvv_vfadd_vv (a b : fp32) : fp32 := fp32_add a b.
Definition rvv_vfadd_vf (a s : fp32) : fp32 := fp32_add a s.
Definition rvv_vfsub_vf (a s : fp32) : fp32 := fp32_sub a s.
Definition rvv_vfrsub_vf (a s : fp32) : fp32 := fp32_sub s a.
Definition rvv_vfmul_vv (a b : fp32) : fp32 := fp32_mul a b.
Definition rvv_vfmul_vf (a s : fp32) : fp32 := fp32_mul a s.
Definition rvv_vfdiv_vv (a b : fp32) : fp32 := fp32_div a b.

(* vor.vx on u32 lanes: scalar is a u32 *)
Definition rvv_vor_vx (a s : Z) : Z := Z.lor a s.
(* vsll.vx on u32 lanes: shift amount is the low 5 bits of the scalar *)
Definition rvv_vsll_vx (a s : Z) : Z := (Z.shiftl a (s mod 32)) mod M32.
(* vmflt.vf: lane < scalar, ordered (false if either is NaN) *)
Definition rvv_vmflt_vf (a s : fp32) : bool :=
  match fp32_compare a s with Some Datatypes.Lt => true | _ => false end.
(* vmslt.vx on i32 lanes: signed a < signed scalar *)
Definition rvv_vmslt_vx (a s : Z) : bool := Z.ltb (s32 a) s.
(* vfmerge.vfm: lane = scalar where mask is set, else the vector lane *)
Definition rvv_vfmerge_vfm (a : fp32) (s : fp32) (m : bool) : fp32 := if m then s else a.
(* vmerge.vvm(op1, op2, mask): lane = op2 where mask is set, else op1 *)
Definition rvv_vmerge_vvm (a b : fp32) (m : bool) : fp32 := if m then b else a.
(* vreinterpret: f32 -> u32, u32 -> f32, f32 -> i32 (i32 lanes are carried as the same 32-bit pattern; signed ops apply s32) *)
Definition rvv_reinterpret_f32_u32 (a : fp32) : Z := bits32 a.
Definition rvv_reinterpret_u32_f32 (a : Z) : fp32 := of32 a.
Definition rvv_reinterpret_f32_i32 (a : fp32) : Z := bits32 a.
