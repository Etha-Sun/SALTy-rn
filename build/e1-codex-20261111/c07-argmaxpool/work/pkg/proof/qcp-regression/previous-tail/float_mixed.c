#include "../../../contracts/neon/neon_contracts.h"
/*@ Import Coq Require Import ArgmaxPool.NeonStructs */
/*@ include strategies "neon_array.strategies" */
void float_mixed(const float *p)
/*@ With (X : list fp32)
    Require FloatArray::full(p, 1, X) * FloatArray::undef_full(p + 1, 3)
    Ensure FloatArray::full(p@pre, 1, X) * FloatArray::undef_full(p@pre + 1, 3) */
{ float32x4_t v; qcpo_vld1q_f32(&v, p) /*@ where base = p, n = 4, idx = 0, S = some_pre(X, 3) */; }
