/* Code/contract analysis only. The old MPOutput map permits this state:
 * out[0..1] unknown, out[2] defined (P), out[3] unknown. A's single-lane
 * store changes out[0] and must preserve the other cells, including P.
 * No executable transformation of A_fixed is proposed here.
 */
#include "neon_contracts.h"
/*@ include strategies "neon_array.strategies" */
/*@ Import Coq Require Import OutputTail.Model */
/*@ Import Coq Require Import OutputTail.MixedViews */
/*@ Extern Coq (c05_gap : list fp32 -> list fp32 -> list (option fp32))
    (UndefStructPredfloat32x4_t : Z -> Assertion) */

void output_mixed_contract(float *out, const float *in)
/*@ With (X : list fp32) (P : list fp32)
    Require FloatArray::undef_full(out, 2) *
      FloatArray::full(pointer_offset(out, 2, float), 1, P) *
      FloatArray::undef_full(pointer_offset(out, 3, float), 1) *
      FloatArray::full(in, 4, X)
    Ensure exists Y, FloatArray::full(in@pre, 4, X) *
      FloatArray::full(out@pre, 1, Y) *
      FloatArray::undef_full(pointer_offset(out@pre, 1, float), 1) *
      FloatArray::full(pointer_offset(out@pre, 2, float), 1, P) *
      FloatArray::undef_full(pointer_offset(out@pre, 3, float), 1) */
{
  float32x4_t v;
  float32x2_t low;
  float32x4_t previous;
  qcpo_vld1q_f32(&v, in) /*@ where base = in, n = 4, idx = 0, S = some_all(X) */;
  qcpo_vget_low_f32(&low, &v);
  qcpo_vst1_lane_f32(out, &low, 0);
  /*@ Assert exists (A : list fp32) (V : list Z) (L : list Z),
      in == in@pre && out == out@pre && Zlength(A) == 1 && Zlength(P) == 1 &&
      FloatArray::full(in, 4, X) * UIntArray::full(v.s, 4, V) *
      UIntArray::full(low.s, 2, L) * UndefStructPredfloat32x4_t(&previous) *
      FloatArray::mixed_full(out, 4, c05_gap(A, P)) */
  qcpo_vld1q_f32(&previous, out) /*@ where base = out, n = 4, idx = 0 */;
}
