/* v1.7.0 smoke unit, no flags: store through uint32_t *, int8_t / uint16_t / uint64_t UVector accesses, byte-lane max/min, byte splat. */
#include "../hvx_contracts.h"

void smoke_store_u32(uint32_t *p, const HVX_Vector *v, size_t m)
/*@ With (V : list Z)
    Require 32 <= m && UIntArray::undef_full(p, m) * UCharArray::full(v->s, 128, V)
    Ensure UIntArray::full(p, 32, hvx_store_u32(V)) * UIntArray::undef_full(p + 32 * sizeof(unsigned int), m - 32) *
           UCharArray::full(v->s, 128, V) */
{
  qcp_p_store_HVX_UVector_uint32_t(p, v);
}

void smoke_load_s8(HVX_Vector *r, const int8_t *p, size_t n)
/*@ With (L : list Z)
    Require 128 <= n && CharArray::full(p, n, L) * UCharArray::undef_full(r->s, 128)
    Ensure CharArray::full(p, n, L) * UCharArray::full(r->s, 128, hvx_load_s8(L, 0)) */
{
  qcp_p_load_HVX_UVector_int8_t(r, p) /*@ where idx = 0 */;
}

void smoke_store_s8(int8_t *p, const HVX_Vector *v, size_t m)
/*@ With (V : list Z)
    Require 128 <= m && CharArray::undef_full(p, m) * UCharArray::full(v->s, 128, V)
    Ensure CharArray::full(p, 128, hvx_store_s8(V)) * CharArray::undef_full(p + 128 * sizeof(signed char), m - 128) *
           UCharArray::full(v->s, 128, V) */
{
  qcp_p_store_HVX_UVector_int8_t(p, v);
}

void smoke_load_u16(HVX_Vector *r, const uint16_t *p, size_t n)
/*@ With (L : list Z)
    Require 128 <= n && UCharArray::full(p, n, L) * UCharArray::undef_full(r->s, 128)
    Ensure UCharArray::full(p, n, L) * UCharArray::full(r->s, 128, hvx_load_u8(L, 0)) */
{
  qcp_p_load_HVX_UVector_uint16_t(r, p) /*@ where idx = 0 */;
}

void smoke_store_u16(uint16_t *p, const HVX_Vector *v, size_t m)
/*@ With (V : list Z)
    Require 128 <= m && UCharArray::undef_full(p, m) * UCharArray::full(v->s, 128, V)
    Ensure UCharArray::full(p, 128, hvx_store_u8(V)) * UCharArray::undef_full(p + 128 * sizeof(unsigned char), m - 128) *
           UCharArray::full(v->s, 128, V) */
{
  qcp_p_store_HVX_UVector_uint16_t(p, v);
}

void smoke_load_u64(HVX_Vector *r, const uint64_t *p, size_t n)
/*@ With (L : list Z)
    Require 128 <= n && UCharArray::full(p, n, L) * UCharArray::undef_full(r->s, 128)
    Ensure UCharArray::full(p, n, L) * UCharArray::full(r->s, 128, hvx_load_u8(L, 0)) */
{
  qcp_p_load_HVX_UVector_uint64_t(r, p) /*@ where idx = 0 */;
}

void smoke_store_u64(uint64_t *p, const HVX_Vector *v, size_t m)
/*@ With (V : list Z)
    Require 128 <= m && UCharArray::undef_full(p, m) * UCharArray::full(v->s, 128, V)
    Ensure UCharArray::full(p, 128, hvx_store_u8(V)) * UCharArray::undef_full(p + 128 * sizeof(unsigned char), m - 128) *
           UCharArray::full(v->s, 128, V) */
{
  qcp_p_store_HVX_UVector_uint64_t(p, v);
}

void smoke_vmaxb(HVX_Vector *r, const HVX_Vector *a, const HVX_Vector *b)
/*@ With (U : list Z) (V : list Z)
    Require UCharArray::undef_full(r->s, 128) * UCharArray::full(a->s, 128, U) * UCharArray::full(b->s, 128, V)
    Ensure UCharArray::full(a->s, 128, U) * UCharArray::full(b->s, 128, V) * UCharArray::full(r->s, 128, hvx_vmaxb(U, V)) */
{
  qcp_p_Q6_Vb_vmax_VbVb(r, a, b);
}

void smoke_vminb(HVX_Vector *r, const HVX_Vector *a, const HVX_Vector *b)
/*@ With (U : list Z) (V : list Z)
    Require UCharArray::undef_full(r->s, 128) * UCharArray::full(a->s, 128, U) * UCharArray::full(b->s, 128, V)
    Ensure UCharArray::full(a->s, 128, U) * UCharArray::full(b->s, 128, V) * UCharArray::full(r->s, 128, hvx_vminb(U, V)) */
{
  qcp_p_Q6_Vb_vmin_VbVb(r, a, b);
}

void smoke_vmaxub(HVX_Vector *r, const HVX_Vector *a, const HVX_Vector *b)
/*@ With (U : list Z) (V : list Z)
    Require UCharArray::undef_full(r->s, 128) * UCharArray::full(a->s, 128, U) * UCharArray::full(b->s, 128, V)
    Ensure UCharArray::full(a->s, 128, U) * UCharArray::full(b->s, 128, V) * UCharArray::full(r->s, 128, hvx_vmaxub(U, V)) */
{
  qcp_p_Q6_Vub_vmax_VubVub(r, a, b);
}

void smoke_vminub(HVX_Vector *r, const HVX_Vector *a, const HVX_Vector *b)
/*@ With (U : list Z) (V : list Z)
    Require UCharArray::undef_full(r->s, 128) * UCharArray::full(a->s, 128, U) * UCharArray::full(b->s, 128, V)
    Ensure UCharArray::full(a->s, 128, U) * UCharArray::full(b->s, 128, V) * UCharArray::full(r->s, 128, hvx_vminub(U, V)) */
{
  qcp_p_Q6_Vub_vmin_VubVub(r, a, b);
}

void smoke_vsplatb(HVX_Vector *r, int x)
/*@ Require UCharArray::undef_full(r->s, 128)
    Ensure UCharArray::full(r->s, 128, hvx_vsplatb(x)) */
{
  qcp_p_Q6_Vb_vsplat_R(r, x);
}
