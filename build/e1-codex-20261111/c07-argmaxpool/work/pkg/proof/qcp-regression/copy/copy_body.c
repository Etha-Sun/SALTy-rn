#include "../../../contracts/neon/neon_contracts.h"
#include "qcp_neon_ptr_ops.h"
/* This ordinary helper probe expands the exact generated copy macro. */
void copy_body(float32x4_t *dst, const float32x4_t *src)
/*@ With (V : list Z)
    Require UIntArray::undef_full(dst->s, 4) * UIntArray::full(src->s, 4, V)
    Ensure UIntArray::full(src@pre->s, 4, V) * UIntArray::full(dst@pre->s, 4, V) */
{ qcp_copy_float32x4_t(dst, src); }
