#include "../../../contracts/neon/neon_contracts.h"
/*@ Import Coq Require Import ArgmaxPool.NeonStructs */
/*@ include strategies "neon_array.strategies" */
void uint_full(const uint32_t *p)
/*@ With (X : list Z)
    Require UIntArray::full(p, 4, X)
    Ensure UIntArray::full(p@pre, 4, X) */
{ uint32x4_t v; qcpo_vld1q_u32(&v, p) /*@ where base = p, n = 4, idx = 0, S = some_all(X) */; }
