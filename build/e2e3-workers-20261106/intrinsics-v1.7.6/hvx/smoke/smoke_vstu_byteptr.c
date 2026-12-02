/* v1.7.0 smoke unit, flag VEKTO_HVX_VSTU_BYTEPTR: same semantics as the v1.6.6 vstu_variable contract, Ensure with a byte-pointer cast. */
#define VEKTO_HVX_VSTU_BYTEPTR
#include "../hvx_contracts.h"

void smoke_vstu(uint8_t *p, unsigned int n, const HVX_Vector *v, size_t m)
/*@ With (V : list Z)
    Require 1 <= n && n <= 128 && n <= m && UCharArray::undef_full(p, m) * UCharArray::full(v->s, 128, V)
    Ensure UCharArray::full(p, n, hvx_vstu_bytes(n, V)) * UCharArray::undef_full(p + n * sizeof(unsigned char), m - n) *
           UCharArray::full(v->s, 128, V) */
{
  qcp_p_Q6_V_vstu_variable(p, n, v);
}
