#include "../hvx_contracts.h"
void smoke(HVX_Vector *r, const HVX_Vector *a, int rt)
/*@ With (U : list Z)
    Require UCharArray::undef_full(r->s, 128) * UCharArray::full(a->s, 128, U)
    Ensure UCharArray::full(a->s, 128, U) * UCharArray::full(r->s, 128, hvx_vror(U, rt)) */
{
  qcp_p_Q6_V_vror_VR(r, a, rt);
}

void smoke_load(HVX_Vector *r, const uint8_t *p, size_t n)
/*@ With (L : list Z)
    Require 128 <= n && UCharArray::full(p, n, L) * UCharArray::undef_full(r->s, 128)
    Ensure UCharArray::full(p, n, L) * UCharArray::full(r->s, 128, hvx_load_u8(L, 0)) */
{
  qcp_p_load_HVX_UVector_uint8_t(r, p) /*@ where idx = 0 */;
}

void smoke_store(uint8_t *p, const HVX_Vector *v, size_t m)
/*@ With (V : list Z)
    Require 128 <= m && UCharArray::undef_full(p, m) * UCharArray::full(v->s, 128, V)
    Ensure UCharArray::full(p, 128, hvx_store_u8(V)) * UCharArray::undef_full(p + 128 * sizeof(unsigned char), m - 128) *
           UCharArray::full(v->s, 128, V) */
{
  qcp_p_store_HVX_UVector_uint8_t(p, v);
}
