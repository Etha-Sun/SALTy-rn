/* v1.7.1 smoke unit: callers of the contracts of the XNNPACK HVX SIMD wrappers (hvx_wrapper_contracts.h), s8 and u8:
   max/min, set1, loadu/storeu, load_tail (mixed window), load_tail_safe, store_tail. */
#include "../hvx_wrapper_contracts.h"

void smoke_w_max_s8(HVX_Vector *r, const HVX_Vector *a, const HVX_Vector *b)
/*@ With (U : list Z) (V : list Z)
    Require UCharArray::undef_full(r->s, 128) * UCharArray::full(a->s, 128, U) * UCharArray::full(b->s, 128, V)
    Ensure UCharArray::full(a->s, 128, U) * UCharArray::full(b->s, 128, V) * UCharArray::full(r->s, 128, hvx_vmaxb(U, V)) */
{
  qcp_p_xnn_max_s8(r, a, b);
}

void smoke_w_min_u8(HVX_Vector *r, const HVX_Vector *a, const HVX_Vector *b)
/*@ With (U : list Z) (V : list Z)
    Require UCharArray::undef_full(r->s, 128) * UCharArray::full(a->s, 128, U) * UCharArray::full(b->s, 128, V)
    Ensure UCharArray::full(a->s, 128, U) * UCharArray::full(b->s, 128, V) * UCharArray::full(r->s, 128, hvx_vminub(U, V)) */
{
  qcp_p_xnn_min_u8(r, a, b);
}

void smoke_w_set1_s8(HVX_Vector *r, signed char v)
/*@ Require UCharArray::undef_full(r->s, 128)
    Ensure UCharArray::full(r->s, 128, hvx_vsplatb(v@pre)) */
{
  qcp_p_xnn_set1_s8(r, v);
}

void smoke_w_loadu_s8(HVX_Vector *r, const int8_t *p, size_t n)
/*@ With (L : list Z)
    Require 128 <= n && CharArray::full(p, n, L) * UCharArray::undef_full(r->s, 128)
    Ensure CharArray::full(p, n, L) * UCharArray::full(r->s, 128, hvx_load_s8(L, 0)) */
{
  qcp_p_xnn_loadu_s8(r, p) /*@ where idx = 0 */;
}

void smoke_w_storeu_u8(uint8_t *p, const HVX_Vector *v, size_t m)
/*@ With (V : list Z)
    Require 128 <= m && UCharArray::undef_full(p, m) * UCharArray::full(v->s, 128, V)
    Ensure UCharArray::full(p, 128, hvx_store_u8(V)) * UCharArray::undef_full(p + 128 * sizeof(unsigned char), m - 128) * UCharArray::full(v->s, 128, V) */
{
  qcp_p_xnn_storeu_u8(p, v);
}

void smoke_w_load_tail_s8(HVX_Vector *r, const int8_t *p, size_t n, unsigned int c)
/*@ With (S : list (option Z))
    Require c <= 128 && 128 <= n && CharArray::mixed_full(p, n, S) * UCharArray::undef_full(r->s, 128)
    Ensure exists (R : list Z), hvx_ld_mix_rel(0, S, R) && CharArray::mixed_full(p, n, S) * UCharArray::full(r->s, 128, R) */
{
  qcp_p_xnn_load_tail_s8(r, p, c) /*@ where idx = 0 */;
}

void smoke_w_load_tail_safe_u8(HVX_Vector *r, const uint8_t *p, size_t n, unsigned int c)
/*@ With (L : list Z)
    Require c <= 128 && c <= n && UCharArray::full(p, n, L) * UCharArray::undef_full(r->s, 128)
    Ensure exists (R : list Z), hvx_ld_mix_rel(0, hvx_some_pre(hvx_win(L, 0, c@pre), 128 - c@pre), R) &&
           UCharArray::full(p, n, L) * UCharArray::full(r->s, 128, R) */
{
  qcp_p_xnn_load_tail_safe_u8(r, p, c) /*@ where idx = 0 */;
}

void smoke_w_store_tail_s8(int8_t *p, const HVX_Vector *v, size_t m, unsigned int c)
/*@ With (V : list Z)
    Require 1 <= c && c <= 128 && c <= m && CharArray::undef_full(p, m) * UCharArray::full(v->s, 128, V)
    Ensure CharArray::full(p, c@pre, hvx_vstu_bytes_s(c@pre, V)) * CharArray::undef_full(p + c@pre * sizeof(signed char), m - c@pre) * UCharArray::full(v->s, 128, V) */
{
  qcp_p_xnn_store_tail_s8(p, v, c);
}

void smoke_w_load_s8(HVX_Vector *r, const int8_t *p, size_t n)
/*@ With (L : list Z)
    Require 128 <= n && ((size_t)p % 128) == 0 && CharArray::full(p, n, L) * UCharArray::undef_full(r->s, 128)
    Ensure CharArray::full(p, n, L) * UCharArray::full(r->s, 128, hvx_load_s8(L, 0)) */
{
  qcp_p_xnn_load_s8(r, p) /*@ where idx = 0 */;
}
