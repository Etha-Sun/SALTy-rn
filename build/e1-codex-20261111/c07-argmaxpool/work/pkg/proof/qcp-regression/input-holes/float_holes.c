#include "../../../contracts/neon/neon_contracts.h"
/*@ Import Coq Require Import ArgmaxPool.NeonStructs ArgmaxPool.MixedWindows */
/*@ Extern Coq (gap_state : list fp32 -> list fp32 -> Z -> list (option fp32)) */
/*@ include strategies "neon_array.strategies" */
void float_holes(const float *p)
/*@ With (X : list fp32) (Y : list fp32)
    Require FloatArray::full(p, 1, X) * FloatArray::undef_full(p + 1, 1) * FloatArray::full(p + 2, 1, Y) * FloatArray::undef_full(p + 3, 1)
    Ensure FloatArray::full(p@pre, 1, X) * FloatArray::undef_full(p@pre + 1, 1) * FloatArray::full(p@pre + 2, 1, Y) * FloatArray::undef_full(p@pre + 3, 1) */
{
  /*@ Assert p == p@pre && Zlength(X) == 1 && Zlength(Y) == 1 && FloatArray::mixed_full(p, 4, gap_state(X, Y, 1)) */
  float32x4_t v;
  qcpo_vld1q_f32(&v, p) /*@ where base = p, n = 4, idx = 0, S = gap_state(X, Y, 1) */;
}
