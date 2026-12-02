#include "../../../contracts/neon/neon_contracts.h"
/*@ Import Coq Require Import ArgmaxPool.NeonStructs */
/*@ include strategies "neon_array.strategies" */
void float_full(const float *p)
/*@ With (X : list fp32)
    Require FloatArray::full(p, 4, X)
    Ensure FloatArray::full(p@pre, 4, X) */
{ float32x4_t v; qcpo_vld1q_f32(&v, p) /*@ where base = p, n = 4, idx = 0, S = some_all(X) */; }
