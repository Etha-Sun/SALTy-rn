#include "../../../contracts/neon/neon_contracts.h"
/*@ Import Coq Require Import ArgmaxPool.NeonStructs ArgmaxPool.MixedWindows */
/*@ Extern Coq (gap_state : list fp32 -> list fp32 -> Z -> list (option fp32)) */
/*@ include strategies "neon_array.strategies" */
void float_pair(const float *p)
/*@ With (X : list fp32) (Y : list fp32)
    Require FloatArray::full(p, 1, X) * FloatArray::undef_full(p + 1, 1) * FloatArray::full(p + 2, 1, Y) * FloatArray::undef_full(p + 3, 3)
    Ensure FloatArray::full(p@pre, 1, X) * FloatArray::undef_full(p@pre + 1, 1) * FloatArray::full(p@pre + 2, 1, Y) * FloatArray::undef_full(p@pre + 3, 3) */
{
  /*@ Assert p == p@pre && Zlength(X) == 1 && Zlength(Y) == 1 && FloatArray::mixed_full(p, 6, gap_state(X, Y, 3)) */
  float32x4_t v0;
  float32x4_t v1;
  qcpo_vld1q_f32(&v0, p) /*@ where base = p, n = 6, idx = 0, S = gap_state(X, Y, 3) */;
  qcpo_vld1q_f32(&v1, p + 2) /*@ where base = p, n = 6, idx = 2, S = gap_state(X, Y, 3) */;
}
