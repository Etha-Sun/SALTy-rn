/* [VEKTO-C-018]: separated input and output buffers.
   [VEKTO-C-019]: lo <= hi.
   [VEKTO-C-candidate]: scalar bounds are in the range produced by
   xnn_init_s8_minmax_scalar_params (XNNPACK microparams-init.c:785-795). */
int c29_equivalent(size_t batch, const int8_t *input, int8_t *out_a, int8_t *out_b,
                  const struct xnn_s8_minmax_params *params)
/*@ With (L : list Z) (lo : Z) (hi : Z) (vf : Z -> Z)
 Require 0 < batch && batch <= 9223372036854775807 && input != 0 && out_a != 0 && out_b != 0 &&
 -128 <= lo && lo <= hi && hi <= 127 && vsl_ok(E1_VLEN, vf) &&
 CharArray::full(input, batch + 7, L) * CharArray::undef_full(out_a, batch) * CharArray::undef_full(out_b, batch) *
 store(&(params->scalar.min), int, lo) * store(&(params->scalar.max), int, hi)
 Ensure __return == 1 &&
 CharArray::full(input@pre, batch@pre + 7, L) *
 CharArray::full(out_a@pre, batch@pre, c29_out(lo, hi, batch@pre, L)) *
 CharArray::full(out_b@pre, batch@pre, c29_out(lo, hi, batch@pre, L)) *
 store(&(params@pre->scalar.min), int, lo) * store(&(params@pre->scalar.max), int, hi) */
{
 test_neon(batch, input, out_a, params) /*@ where L = L, lo = lo, hi = hi */;
 test_rvv(batch, input, out_b, params) /*@ where L = L, lo = lo, hi = hi, vf = vf */;
 return c29_same(batch, out_a, out_b) /*@ where Y = c29_out(lo, hi, batch, L) */;
}
