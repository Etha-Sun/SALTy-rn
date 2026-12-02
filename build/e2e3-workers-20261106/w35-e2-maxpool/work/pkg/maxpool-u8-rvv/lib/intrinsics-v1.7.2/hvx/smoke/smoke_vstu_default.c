/* v1.7.0 smoke unit, NO flags: caller of the original (v1.6.6) qcp_p_Q6_V_vstu_variable contract.  Recorded outcome (W34 R3): symbolic
   execution completes, then QCP stops while printing the Coq goal ("unsupported sizeof type 0": pointer arithmetic on `void *` in the
   Ensure).  check_hvx.py records the observed outcome of this unit in status.json (it does not gate on it); use
   VEKTO_HVX_VSTU_BYTEPTR (smoke_vstu_byteptr.c) to get a goal file. */
#include "../hvx_contracts.h"

void smoke_vstu_default(uint8_t *p, unsigned int n, const HVX_Vector *v, size_t m)
/*@ With (V : list Z)
    Require 1 <= n && n <= 128 && n <= m && UCharArray::undef_full(p, m) * UCharArray::full(v->s, 128, V)
    Ensure UCharArray::full(p, n, hvx_vstu_bytes(n, V)) * UCharArray::undef_full(p + n * sizeof(unsigned char), m - n) *
           UCharArray::full(v->s, 128, V) */
{
  qcp_p_Q6_V_vstu_variable(p, n, v);
}
