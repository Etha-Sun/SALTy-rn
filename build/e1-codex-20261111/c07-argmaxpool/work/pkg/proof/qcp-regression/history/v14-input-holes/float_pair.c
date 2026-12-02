#include "../../../contracts/neon/neon_contracts.h"
/*@ Import Coq Require Import ArgmaxPool.NeonStructs */
/*@ include strategies "neon_array.strategies" */
void float_pair(const float *p)
/*@ With (X : list fp32) (Y : list fp32)
    Require FloatArray::full(p, 1, X) * FloatArray::undef_full(p + 1, 1) * FloatArray::full(p + 2, 1, Y) * FloatArray::undef_full(p + 3, 3)
    Ensure FloatArray::full(p@pre, 1, X) * FloatArray::undef_full(p@pre + 1, 1) * FloatArray::full(p@pre + 2, 1, Y) * FloatArray::undef_full(p@pre + 3, 3) */
{
  /* This diagnostic cut intentionally forgets Y. It is not an approved kernel annotation. */
  /*@ Assert p == p@pre && Zlength(Y) == 1 && FloatArray::full(p, 1, X) * FloatArray::undef_full(p + 1, 5) */
  float32x4_t v0;
  float32x4_t v1;
  qcpo_vld1q_f32(&v0, p) /*@ where base = p, n = 6, m = 1, u = 5, idx = 0 */;
  qcpo_vld1q_f32(&v1, p + 2) /*@ where base = p + 2, n = 4, m = 1, u = 3, idx = 0 */;
}
