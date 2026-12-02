#include "../../../contracts/neon/neon_contracts.h"
/*@ Import Coq Require Import ArgmaxPool.NeonStructs */
/*@ include strategies "neon_array.strategies" */
void uint_mixed(const uint32_t *p)
/*@ With (X : list Z)
    Require UIntArray::full(p, 1, X) * UIntArray::undef_full(p + 1, 3)
    Ensure UIntArray::full(p@pre, 1, X) * UIntArray::undef_full(p@pre + 1, 3) */
{ uint32x4_t v; qcpo_vld1q_u32(&v, p) /*@ where base = p, n = 4, idx = 0, S = some_pre(X, 3) */; }
