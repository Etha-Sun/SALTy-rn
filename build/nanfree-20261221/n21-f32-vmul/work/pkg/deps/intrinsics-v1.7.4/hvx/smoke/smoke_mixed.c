/* v1.7.0 smoke unit, flag VEKTO_HVX_LOAD_MIXED: partially initialised windows (W35).  UVector and aligned Vector loads, uint8_t and int8_t. */
#define VEKTO_HVX_LOAD_MIXED
#include "../hvx_contracts.h"

void smoke_loadu_u8_mixed(HVX_Vector *r, const uint8_t *p, size_t n)
/*@ With (S : list (option Z))
    Require 128 <= n && UCharArray::mixed_full(p, n, S) * UCharArray::undef_full(r->s, 128)
    Ensure exists (R : list Z), hvx_ld_mix_rel(0, S, R) && UCharArray::mixed_full(p, n, S) * UCharArray::full(r->s, 128, R) */
{
  qcp_p_load_HVX_UVector_uint8_t(r, p) /*@ where idx = 0 */;
}

void smoke_loadu_s8_mixed(HVX_Vector *r, const int8_t *p, size_t n)
/*@ With (S : list (option Z))
    Require 128 <= n && CharArray::mixed_full(p, n, S) * UCharArray::undef_full(r->s, 128)
    Ensure exists (R : list Z), hvx_ld_mix_rel(0, S, R) && CharArray::mixed_full(p, n, S) * UCharArray::full(r->s, 128, R) */
{
  qcp_p_load_HVX_UVector_int8_t(r, p) /*@ where idx = 0 */;
}

void smoke_loada_u8_mixed(HVX_Vector *r, const uint8_t *p, size_t n)
/*@ With (S : list (option Z))
    Require 128 <= n && ((size_t)p % 128) == 0 && UCharArray::mixed_full(p, n, S) * UCharArray::undef_full(r->s, 128)
    Ensure exists (R : list Z), hvx_ld_mix_rel(0, S, R) && UCharArray::mixed_full(p, n, S) * UCharArray::full(r->s, 128, R) */
{
  qcp_p_load_HVX_Vector_uint8_t(r, p) /*@ where idx = 0 */;
}

void smoke_loada_s8_mixed(HVX_Vector *r, const int8_t *p, size_t n)
/*@ With (S : list (option Z))
    Require 128 <= n && ((size_t)p % 128) == 0 && CharArray::mixed_full(p, n, S) * UCharArray::undef_full(r->s, 128)
    Ensure exists (R : list Z), hvx_ld_mix_rel(0, S, R) && CharArray::mixed_full(p, n, S) * UCharArray::full(r->s, 128, R) */
{
  qcp_p_load_HVX_Vector_int8_t(r, p) /*@ where idx = 0 */;
}
