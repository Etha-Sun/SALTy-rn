(* Lane-function contracts for the AVX intrinsics used by
   xnn_f32_vsigmoid_ukernel__avx_rr2_p5_div_u16 (arithmetic / bitwise / mask group).
   Each Definition is the per-lane meaning of one intrinsic: result lane j = F(input lanes j).
   Faithfulness evidence: differential tests against gcc -mavx (difftest/ in the package), not proof. *)
From Coq Require Import ZArith.
From SimpleC.SL Require Import FloatLib.
From AvxX Require Import LaneBase.
Local Open Scope Z_scope.

(* _mm256_add_ps, _mm256_sub_ps, _mm256_mul_ps, _mm256_div_ps *)
Definition avx_add_ps (a b : fp32) : fp32 := fp32_add a b.
Definition avx_sub_ps (a b : fp32) : fp32 := fp32_sub a b.
Definition avx_mul_ps (a b : fp32) : fp32 := fp32_mul a b.
Definition avx_div_ps (a b : fp32) : fp32 := fp32_div a b.

(* _mm256_and_ps: bitwise AND of the 32-bit patterns *)
Definition avx_and_ps (a b : fp32) : fp32 := of32 (Z.land (bits32 a) (bits32 b)).
(* _mm256_or_ps: bitwise OR of the 32-bit patterns *)
Definition avx_or_ps (a b : fp32) : fp32 := of32 (Z.lor (bits32 a) (bits32 b)).
(* _mm256_andnot_ps(a, b) = (~a) & b *)
Definition avx_andnot_ps (a b : fp32) : fp32 := of32 (Z.land (Z.lnot (bits32 a)) (bits32 b)).
(* _mm256_cmp_ps(a, b, _CMP_LT_OS): all-ones lane if a < b (ordered, false on NaN), else 0 *)
Definition avx_cmp_lt_os (a b : fp32) : fp32 :=
  match fp32_compare a b with
  | Some Datatypes.Lt => of32 4294967295
  | _ => of32 0
  end.
(* _mm256_blendv_ps(a, b, m): lane = b if the sign bit of m's lane is set, else a *)
Definition avx_blendv_ps (a b m : fp32) : fp32 :=
  if Z.testbit (bits32 m) 31 then b else a.
(* _mm_slli_epi32(a, c) on one 32-bit integer lane (a a bit pattern in [0,2^32)):
   logical shift left by the immediate; counts above 31 give 0 *)
Definition avx_slli_epi32 (a c : Z) : Z :=
  if andb (0 <=? c) (c <=? 31) then (Z.shiftl a c) mod M32 else 0.
(* _mm_castps_si128 / _mm_castsi128_ps / _mm256_castps256_ps128 / ... : lane bit patterns unchanged *)
Definition avx_castps_si (a : fp32) : Z := bits32 a.
Definition avx_castsi_ps (a : Z) : fp32 := of32 a.

(* _mm256_set1_epi32(i): the 32-bit pattern of the int argument *)
Definition avx_set1_epi32 (i : Z) : Z := i mod M32.
