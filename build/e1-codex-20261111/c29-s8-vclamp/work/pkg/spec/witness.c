void c29_witness(void)
/*@ Require emp Ensure emp */
{
 int8_t input[8] = {0,0,0,0,0,0,0,0};
 int8_t a[1];
 int8_t b[1];
 struct xnn_s8_minmax_params params;
 params.scalar.min = -1;
 params.scalar.max = 1;
 c29_equivalent(1, input, a, b, &params)
 /*@ where L = c29_zeros,
 lo = -1, hi = 1, vf = c29_minvl(E1_VLEN) */;
 /*@ Assert CharArray::undef_full(input, 8) * CharArray::undef_full(a, 1) * CharArray::undef_full(b, 1) *
 store(&(params.scalar.min), int, -1) * store(&(params.scalar.max), int, 1) */
}
