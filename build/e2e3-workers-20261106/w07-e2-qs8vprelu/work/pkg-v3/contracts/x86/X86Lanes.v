(* x86 (SSE4.1/AVX2) intrinsic contract library, Coq part: the named lane functions used by
   contracts/x86/x86_contracts.h.  Representation (see the header): __m256i / __m256 = 8 x int32 lanes
   (float lanes are their signed 32-bit patterns), __m128i = 4 x int32 words (little-endian; byte k of word w
   is wrap8(w >> 8k)).  Memory is an int8 (signed char) array.
   Every `x86_*` function below is differential-tested against the real instruction (gcc -mavx2, x86-64 host);
   see ledger.json "intrinsic_difftest".  Float results (mul/add) are exact except for the payload of a NaN
   result (compilers may commute the operands, so the payload is not a property of the intrinsic): the test
   compares NaN results as "both NaN". *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From Flocq.IEEE754 Require Import Bits.
From PreluSpec Require Import PreluCore.
Import ListNotations.
Local Open Scope Z_scope.

(* ---------- float32 <-> signed 32-bit lane ---------- *)
Definition x86_f_of_lane (z : Z) : fp32 := fp32_of_bits (z mod 2 ^ 32).
Definition x86_lane_of_f (x : fp32) : Z := wrap32 (bits_of_fp32 x).

(* ---------- bytes / halves of a 32-bit word ---------- *)
Definition wrap8 (z : Z) : Z := (z + 128) mod 256 - 128.
Definition wrap16 (z : Z) : Z := (z + 32768) mod 65536 - 32768.
Definition x86_byte (w k : Z) : Z := wrap8 (Z.shiftr w (8 * k)).
Definition x86_ubyte (w k : Z) : Z := (Z.shiftr w (8 * k)) mod 256.
Definition x86_half (w k : Z) : Z := wrap16 (Z.shiftr w (16 * k)).
Definition x86_le32 (b0 b1 b2 b3 : Z) : Z :=
  wrap32 ((b0 mod 256) + 256 * (b1 mod 256) + 65536 * (b2 mod 256) + 16777216 * (b3 mod 256)).
Definition x86_h2w (lo hi : Z) : Z := wrap32 ((lo mod 65536) + 65536 * (hi mod 65536)).

(* ---------- 256-bit integer / float lane functions ---------- *)
Definition x86_sub_epi32 (a b : Z) : Z := wrap32 (a - b).
Definition x86_mullo_epi32 (a b : Z) : Z := wrap32 (a * b).
Definition x86_cmpgt_epi32 (a b : Z) : Z := if b <? a then -1 else 0.
(* vpblendvb: byte i of the result is byte i of b when the top bit of byte i of m is set, else of a *)
Definition x86_blendv_epi8 (a b m : Z) : Z :=
  let sel := wrap32 ((if Z.testbit m 7 then 255 else 0) + (if Z.testbit m 15 then 65280 else 0)
                     + (if Z.testbit m 23 then 16711680 else 0) + (if Z.testbit m 31 then 4278190080 else 0)) in
  Z.lor (Z.land a (Z.lnot sel)) (Z.land b sel).
(* vblendvps: lane = b when the sign bit of the mask lane is set *)
Definition x86_blendv_ps (a b m : Z) : Z := if m <? 0 then b else a.
Definition x86_set1_ps (x : fp32) : Z := x86_lane_of_f x.
Definition x86_cvtepi32_ps (a : Z) : Z := x86_lane_of_f (fp32_of_Z a).
Definition x86_mul_ps (a b : Z) : Z := x86_lane_of_f (fp32_mul (x86_f_of_lane a) (x86_f_of_lane b)).
Definition x86_add_ps (a b : Z) : Z := x86_lane_of_f (fp32_add (x86_f_of_lane a) (x86_f_of_lane b)).
Definition x86_min_ps (a b : Z) : Z := x86_lane_of_f (x86_min (x86_f_of_lane a) (x86_f_of_lane b)).
Definition x86_max_ps (a b : Z) : Z := x86_lane_of_f (x86_max (x86_f_of_lane a) (x86_f_of_lane b)).
Definition x86_sel128 (imm a b : Z) : Z := if imm =? 0 then a else b.

(* ---------- 128-bit (word view) lane functions ---------- *)
(* pmovsxbd on the low 8 bytes of two words *)
Definition x86_cvtepi8_epi32 (w k : Z) : Z := x86_byte w k.
(* packssdw: two 32-bit words -> one word of two saturated halves *)
Definition x86_packs_epi32 (x y : Z) : Z := x86_h2w (sat16 x) (sat16 y).
(* packsswb: two words (four halves) -> one word of four saturated bytes *)
Definition x86_packs_epi16 (u v : Z) : Z :=
  x86_le32 (sat8 (x86_half u 0)) (sat8 (x86_half u 1)) (sat8 (x86_half v 0)) (sat8 (x86_half v 1)).
(* psrlq (64-bit lanes = word pairs lo/hi) and psrld *)
Definition x86_srli_epi64_lo (imm lo hi : Z) : Z :=
  if 63 <? imm then 0
  else wrap32 ((Z.shiftr ((lo mod 4294967296) + 4294967296 * (hi mod 4294967296)) imm) mod 4294967296).
Definition x86_srli_epi64_hi (imm lo hi : Z) : Z :=
  if 63 <? imm then 0
  else wrap32 ((Z.shiftr ((lo mod 4294967296) + 4294967296 * (hi mod 4294967296)) imm) / 4294967296).
Definition x86_srli_epi32 (imm w : Z) : Z :=
  if 31 <? imm then 0 else wrap32 (Z.shiftr (w mod 4294967296) imm).
(* pextrb: zero-extended byte imm of the register *)
Definition x86_extract_epi8 (imm a0 a1 a2 a3 : Z) : Z :=
  x86_ubyte (if imm / 4 =? 0 then a0 else if imm / 4 =? 1 then a1 else if imm / 4 =? 2 then a2 else a3) (imm mod 4).

(* ---------- memory-facing functions: the bytes written by the stores ---------- *)
Definition x86_st64 (a0 a1 : Z) : list Z :=
  [x86_byte a0 0; x86_byte a0 1; x86_byte a0 2; x86_byte a0 3; x86_byte a1 0; x86_byte a1 1; x86_byte a1 2; x86_byte a1 3].
Definition x86_st32 (a0 : Z) : list Z := [x86_byte a0 0; x86_byte a0 1; x86_byte a0 2; x86_byte a0 3].
Definition x86_st16 (a0 : Z) : list Z := [x86_byte a0 0; x86_byte a0 1].
