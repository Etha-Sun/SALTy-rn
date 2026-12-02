(* List-level (whole-register) functions of the AArch64 NEON intrinsic contracts used by xnn_f32_qs8_vcvt_ukernel__neonv8_u32.
   Each vector is the list of its lanes (lane 0 first; little-endian AArch64).  Float vectors hold binary32 values,
   integer vectors hold the signed lane value as Z (uint32x2_t / uint16x4_t: the unsigned lane value).
   The per-lane arithmetic is the named lane functions of NeonLanes.v; the data-movement functions below are
   differential-tested against the real instructions (qemu-aarch64) as faithfulness evidence. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From CvtLanes Require Import LaneBase CvtOps NeonLanes RvvLists.
Import ListNotations.
Local Open Scope Z_scope.

Definition nz0 : fp32 := of32 0.

Definition neon_dup_list {A : Type} (x : A) (n : Z) : list A := vgen n (fun _ => x).

(* float vectors are lists of the bit patterns of their lanes (QCP-001) *)
Definition neon_vld1q_f32_list (L : list fp32) : list Z := vgen 4 (fun j => bits32 (Znth j L nz0)).
Definition neon_vmulq_f32_list (X Y : list Z) : list Z :=
  vgen 4 (fun j => bits32 (neon_vmulq_f32 (of32 (Znth j X 0)) (of32 (Znth j Y 0)))).
Definition neon_vcvtnq_s32_f32_list (X : list Z) : list Z :=
  vgen 4 (fun j => neon_vcvtnq_s32_f32 (of32 (Znth j X 0))).
Definition neon_vqmovn_s32_list (X : list Z) : list Z := vgen 4 (fun j => neon_vqmovn_s32 (Znth j X 0)).
Definition neon_vqaddq_s16_list (X Y : list Z) : list Z :=
  vgen 8 (fun j => neon_vqaddq_s16 (Znth j X 0) (Znth j Y 0)).
Definition neon_vqmovn_s16_list (X : list Z) : list Z := vgen 8 (fun j => neon_vqmovn_s16 (Znth j X 0)).
Definition neon_vcombine_s16_list (X Y : list Z) : list Z :=
  vgen 8 (fun j => if j <? 4 then Znth j X 0 else Znth (j - 4) Y 0).
Definition neon_vcombine_s8_list (X Y : list Z) : list Z :=
  vgen 16 (fun j => if j <? 8 then Znth j X 0 else Znth (j - 8) Y 0).
(* EXT: the 8 lanes n .. n+7 of the concatenation a:b *)
Definition neon_vext_s8_list (n : Z) (X Y : list Z) : list Z :=
  vgen 8 (fun j => if n + j <? 8 then Znth (n + j) X 0 else Znth (n + j - 8) Y 0).

Definition m256 (z : Z) : Z := z mod 256.
Definition pack16 (b0 b1 : Z) : Z := m256 b0 + 256 * m256 b1.
Definition pack32 (b0 b1 b2 b3 : Z) : Z := m256 b0 + 256 * m256 b1 + 65536 * m256 b2 + 16777216 * m256 b3.
Definition sbyte (z : Z) : Z := if z <? 128 then z else z - 256.
Definition u16_bytes (x : Z) : list Z := [sbyte (x mod 256); sbyte (x / 256 mod 256)].
Definition u32_bytes (x : Z) : list Z :=
  [sbyte (x mod 256); sbyte (x / 256 mod 256); sbyte (x / 65536 mod 256); sbyte (x / 16777216 mod 256)].

Definition neon_vreinterpret_u32_s8_list (X : list Z) : list Z :=
  vgen 2 (fun j => pack32 (Znth (4 * j) X 0) (Znth (4 * j + 1) X 0) (Znth (4 * j + 2) X 0) (Znth (4 * j + 3) X 0)).
Definition neon_vreinterpret_u16_s8_list (X : list Z) : list Z :=
  vgen 4 (fun j => pack16 (Znth (2 * j) X 0) (Znth (2 * j + 1) X 0)).

Definition neon_vst1_lane_u32_list (V : list Z) (lane : Z) : list Z := u32_bytes (Znth lane V 0).
Definition neon_vst1_lane_u16_list (V : list Z) (lane : Z) : list Z := u16_bytes (Znth lane V 0).
Definition neon_vst1_lane_s8_list (V : list Z) (lane : Z) : list Z := [Znth lane V 0].

Definition lanes_in (lo hi : Z) (V : list Z) : Prop := Forall (fun z => lo <= z <= hi) V.
