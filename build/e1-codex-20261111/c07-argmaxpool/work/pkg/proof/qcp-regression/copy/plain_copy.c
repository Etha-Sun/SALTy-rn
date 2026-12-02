#include "../../../contracts/neon/neon_contracts.h"
/* Diagnostic isolation of the generated copy's aggregate assignment.
   Not substituted for the macro in any verified kernel. */
void plain_copy(float32x4_t *dst, const float32x4_t *src)
/*@ With (V : list Z)
    Require UIntArray::undef_full(dst->s, 4) * UIntArray::full(src->s, 4, V)
    Ensure UIntArray::full(src@pre->s, 4, V) * UIntArray::full(dst@pre->s, 4, V) */
{ *dst = *src; }
