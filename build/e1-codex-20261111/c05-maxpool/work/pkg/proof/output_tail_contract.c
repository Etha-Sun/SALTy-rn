/* Code/contract analysis only: no hardware memory-range experiment.
 * The sequence is A_fixed's C=1 first-pass tail store followed by the
 * later-pass vprev load. The surrounding max tree is irrelevant to which
 * output cells have defined Float values after the single-lane store.
 */
#include "neon_contracts.h"
/*@ include strategies "neon_array.strategies" */
/*@ Import Coq Require Import OutputTail.Model */

void output_tail_contract(float *out, const float *in)
/*@ With (X : list fp32)
    Require FloatArray::undef_full(out, 4) * FloatArray::full(in, 4, X)
    Ensure exists Y, FloatArray::full(in@pre, 4, X) *
      FloatArray::full(out@pre, 1, Y) *
      FloatArray::undef_full(pointer_offset(out@pre, 1, float), 3) */
{
  float32x4_t v;
  float32x2_t low;
  float32x4_t previous;
  qcpo_vld1q_f32(&v, in) /*@ where base = in, n = 4, idx = 0, S = some_all(X) */;
  qcpo_vget_low_f32(&low, &v);
  qcpo_vst1_lane_f32(out, &low, 0);
  qcpo_vld1q_f32(&previous, out) /*@ where base = out, n = 4, idx = 0 */;
}
