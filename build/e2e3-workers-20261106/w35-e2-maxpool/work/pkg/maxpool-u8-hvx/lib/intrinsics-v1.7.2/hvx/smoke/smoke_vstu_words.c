/* v1.7.0 smoke unit, flag VEKTO_HVX_VSTU_WORDS: vstu_variable into a uint32_t array, n = 4 * c bytes (W33 H2). */
#define VEKTO_HVX_VSTU_WORDS
#include "../hvx_contracts.h"

void smoke_vstu_words(uint32_t *p, unsigned int c, const HVX_Vector *v, size_t m)
/*@ With (V : list Z)
    Require 1 <= c && c <= 31 && c <= m && UIntArray::undef_full(p, m) * UCharArray::full(v->s, 128, V)
    Ensure UIntArray::full(p, c, hvx_vstu_words(4 * c, V)) * UIntArray::undef_full(p + c * sizeof(unsigned int), m - c) *
           UCharArray::full(v->s, 128, V) */
{
  qcp_p_Q6_V_vstu_variable(p, 4 * c, v);
}
