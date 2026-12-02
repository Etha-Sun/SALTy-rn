/* [VEKTO-C-018]: separated input and output buffers.
   [VEKTO-C-019]: ordered scalar clamp bounds. */
int c30_equivalent(size_t batch, const uint8_t *input, uint8_t *out_a, uint8_t *out_b,
                  const struct xnn_u8_minmax_params *params)
/*@ With (L : list Z) (lo : Z) (hi : Z) (vf : Z -> Z)
 Require 0 < batch && input != 0 && out_a != 0 && out_b != 0 &&
 0 <= lo && lo <= hi && hi <= 255 && c30_bytes(L) && Zlength(L) == batch && vsl_ok(E1_VLEN, vf) &&
 UCharArray::full(input, batch, L) * UCharArray::undef_full(pointer_offset(input,batch,unsigned char),7) * UCharArray::undef_full(out_a, batch) * UCharArray::undef_full(out_b, batch) *
 store(&(params->scalar.min), unsigned int, lo) * store(&(params->scalar.max), unsigned int, hi)
 Ensure __return == 1 &&
 UCharArray::full(input@pre, batch@pre, L) * UCharArray::undef_full(pointer_offset(input@pre,batch@pre,unsigned char),7) *
 UCharArray::full(out_a@pre, batch@pre, c30_prefix(lo, hi, batch@pre, L)) *
 UCharArray::full(out_b@pre, batch@pre, c30_prefix(lo, hi, batch@pre, L)) *
 store(&(params@pre->scalar.min), unsigned int, lo) * store(&(params@pre->scalar.max), unsigned int, hi) */
{
 test_neon(batch, input, out_a, params) /*@ where L = L, lo = lo, hi = hi */;
 test_rvv(batch, input, out_b, params) /*@ where L = L, lo = lo, hi = hi, vf = vf */;
 return c30_same(batch, out_a, out_b) /*@ where Y = c30_prefix(lo, hi, batch, L) */;
}
