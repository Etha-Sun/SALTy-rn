/* v1.7.0 smoke unit, flag VEKTO_HVX_LOAD_MIXED + the library strategy file strategies/hvx_array.strategies (qcp -slp):
   callers that hold the PLAIN resources (all cells defined; defined prefix followed by an undefined tail) use the mixed-window load contracts. */
#define VEKTO_HVX_LOAD_MIXED
#include "../hvx_contracts.h"
/*@ include strategies "hvx_array.strategies" */

/* all cells defined: UCharArray::full -> mixed_full with hvx_some_all */
void smoke_conv_full(HVX_Vector *r, const uint8_t *p, size_t n)
/*@ With (L : list Z)
    Require 128 <= n && UCharArray::full(p, n, L) * UCharArray::undef_full(r->s, 128)
    Ensure exists (R : list Z), hvx_ld_mix_rel(0, hvx_some_all(L), R) && UCharArray::full(p, n, L) * UCharArray::full(r->s, 128, R) */
{
  qcp_p_load_HVX_UVector_uint8_t(r, p) /*@ where idx = 0, b = p, n = n, S = hvx_some_all(L) */;
}

/* tail window: the first m cells are defined, the u remaining cells are not (the XNN_OOB_READS tail of an int8_t kernel) */
void smoke_conv_prefix(HVX_Vector *r, const int8_t *p, size_t m, size_t u)
/*@ With (L : list Z)
    Require 0 <= m && 0 <= u && 128 <= m + u && CharArray::full(p, m, L) * CharArray::undef_full(p + m * sizeof(signed char), u) *
            UCharArray::undef_full(r->s, 128)
    Ensure exists (R : list Z), hvx_ld_mix_rel(0, hvx_some_pre(L, u), R) &&
           CharArray::full(p, m, L) * CharArray::undef_full(p + m * sizeof(signed char), u) * UCharArray::full(r->s, 128, R) */
{
  qcp_p_load_HVX_UVector_int8_t(r, p) /*@ where idx = 0, b = p, n = m + u, S = hvx_some_pre(L, u) */;
}
