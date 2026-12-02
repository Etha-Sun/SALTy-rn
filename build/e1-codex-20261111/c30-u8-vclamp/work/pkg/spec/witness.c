void c30_witness(void)
/*@ Require emp Ensure emp */
{
 uint8_t input[8] = {0,0,0,0,0,0,0,0};
 uint8_t a[1];
 uint8_t b[1];
 struct xnn_u8_minmax_params params;
 params.scalar.min = 0;
 params.scalar.max = 1;
 /*@ Assert UCharArray::full(input,1,c30_zeros) * UCharArray::undef_full(pointer_offset(input,1,unsigned char),7) *
 UCharArray::undef_full(a,1) * UCharArray::undef_full(b,1) *
 store(&(params.scalar.min),unsigned int,0) * store(&(params.scalar.max),unsigned int,1) */
 c30_equivalent(1, input, a, b, &params)
 /*@ where L = c30_zeros,
 lo = 0, hi = 1, vf = c30_minvl(E1_VLEN) */;
 /*@ Assert UCharArray::undef_full(input, 8) * UCharArray::undef_full(a, 1) * UCharArray::undef_full(b, 1) *
 store(&(params.scalar.min), unsigned int, 0) * store(&(params.scalar.max), unsigned int, 1) */
}
