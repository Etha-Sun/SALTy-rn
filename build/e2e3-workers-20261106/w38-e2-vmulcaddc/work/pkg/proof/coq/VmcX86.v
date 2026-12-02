(* VmcX86: exact functional model of the x86 SSE kernel xnn_f32_vmulcaddc_minmax_ukernel_c4__sse_2x (same shape as VmcSpec).
   Lane function: mulps, addps (SDM NaN rules), maxps with the lower bound, minps with the upper bound. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From X86Lib Require Import X86Base.
Require Import Vmc.VmcSpec.
Import ListNotations.
Local Open Scope Z_scope.

Definition vx_lane (x s b lo hi : Z) : Z :=
  l_min_ps (l_max_ps (l_add_ps (l_mul_ps x s) b) lo) hi.

Definition vx_lane_bits (X W : list fp32) (lo hi : fp32) (is_f r j : Z) : Z :=
  vx_lane (bits_of_fp32 (Znth (r * is_f + j) X fz))
          (bits_of_fp32 (Znth (8 * (j / 4) + j mod 4) W fz))
          (bits_of_fp32 (Znth (8 * (j / 4) + 4 + j mod 4) W fz))
          (bits_of_fp32 lo) (bits_of_fp32 hi).
Definition vx_val (X W : list fp32) (lo hi : fp32) (is_f r j : Z) : fp32 := fp32_of_bits (vx_lane_bits X W lo hi is_f r j).

Definition vx_mem2 (X W : list fp32) (lo hi : fp32) (cf is_f os_f nout p jd0 jd1 : Z) : list (option fp32) :=
  g_mem (vx_val X W lo hi is_f) cf os_f nout p jd0 jd1.
Definition vx_mem (X W : list fp32) (lo hi : fp32) (cf is_f os_f nout p jd : Z) : list (option fp32) :=
  vx_mem2 X W lo hi cf is_f os_f nout p jd jd.
Definition vx_final (X W : list fp32) (lo hi : fp32) (R cf is_f os_f nout : Z) : list (option fp32) :=
  vx_mem X W lo hi cf is_f os_f nout ((R + 1) / 2) 0.

(* register lanes: the result of the chain mul, add, max, min on lanes j0 .. j0+3 of row r *)
Definition vx_vec (X W : list fp32) (lo hi : fp32) (is_f r j0 : Z) : list Z :=
  agen 4 (fun j => vx_lane_bits X W lo hi is_f r (j0 + j)).

Definition vx_nn (a : fp32) : Prop := X86Base.isnan32 (bits_of_fp32 a) = false.

Definition vx_st (L : list (option fp32)) (X W : list fp32) (lo hi : fp32) (cf isf osf nout p jd0 jd1 : Z) : Prop :=
  L = vx_mem2 X W lo hi cf isf osf nout p jd0 jd1.
