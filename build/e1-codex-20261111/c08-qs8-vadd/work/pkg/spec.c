/* Exact byte equality for original A versus Bopt_fixed. [VEKTO-C-018]
   Inputs (including seven readable padding bytes), outputs, and params fields
   use the separated memory resources stated below. VLEN is 128/256/512;
   QS8_VLMAX is respectively 32/64/128. No in-place call is covered. */
#include <stddef.h>
#include <stdint.h>
#include "src/xnnpack/microparams.h"
#ifndef QS8_VLMAX
#define QS8_VLMAX 32
#endif
#if QS8_VLMAX == 32
#include "contracts/callees-vlen128.h"
#elif QS8_VLMAX == 64
#include "contracts/callees-vlen256.h"
#elif QS8_VLMAX == 128
#include "contracts/callees-vlen512.h"
#else
#error Unsupported VLEN profile
#endif
int equivalent(size_t batch, const int8_t* a, const int8_t* b,
               int8_t* out_a, int8_t* out_b,
               const struct xnn_qs8_add_minmax_params* params) /*@ With (A : list Z) (B : list Z) (vf : Z -> Z) (azp : Z) (bzp : Z) (bias : Z) (am : Z) (bm : Z) (sh : Z) (ozp : Z) (omin : Z) (omax : Z)
 Require 0 < batch && batch <= 18446744073709551608 && a != 0 && b != 0 && out_a != 0 && out_b != 0 && Zlength(A)==batch+7 && Zlength(B)==batch+7 && vsl_ok(QS8_VLMAX,vf) && -128 <= azp && azp <= 127 && -128 <= bzp && bzp <= 127 && -2097152 <= am && am <= 2097152 && -2097152 <= bm && bm <= 2097152 && 12 <= sh && sh <= 30 && -32768 <= ozp && ozp <= 32767 && -128 <= omin && omin <= 127 && -128 <= omax && omax <= 127 && -2147483648 <= bias && bias <= 2147483647 && CharArray::full(a,batch+7,A) * CharArray::full(b,batch+7,B) * CharArray::undef_full(out_a,batch) * CharArray::undef_full(out_b,batch) * store(&(params->scalar.a_zero_point), char, azp) * store(&(params->scalar.b_zero_point), char, bzp) * store(&(params->scalar.bias), int, bias) * store(&(params->scalar.a_multiplier), int, am) * store(&(params->scalar.b_multiplier), int, bm) * store(&(params->scalar.shift), int, sh) * store(&(params->scalar.output_zero_point), short, ozp) * store(&(params->scalar.output_min), char, omin) * store(&(params->scalar.output_max), char, omax)
 Ensure __return == 1 && CharArray::full(a,batch+7,A) * CharArray::full(b,batch+7,B) * CharArray::full(out_a,batch,qs8_list(azp, bzp, am, bm, sh, ozp, omin, omax,sublist(0,batch,A),sublist(0,batch,B))) * CharArray::full(out_b,batch,qs8_list(azp, bzp, am, bm, sh, ozp, omin, omax,sublist(0,batch,A),sublist(0,batch,B))) * store(&(params->scalar.a_zero_point), char, azp) * store(&(params->scalar.b_zero_point), char, bzp) * store(&(params->scalar.bias), int, bias) * store(&(params->scalar.a_multiplier), int, am) * store(&(params->scalar.b_multiplier), int, bm) * store(&(params->scalar.shift), int, sh) * store(&(params->scalar.output_zero_point), short, ozp) * store(&(params->scalar.output_min), char, omin) * store(&(params->scalar.output_max), char, omax) */
{
  test_neon(batch, a, b, out_a, params);
  test_rvv(batch, a, b, out_b, params) /*@ where vf=vf */;
  /*@ Inv batch==batch@pre && a==a@pre && b==b@pre && out_a==out_a@pre && out_b==out_b@pre && params==params@pre && 0 <= i && i <= batch && 0 < batch && batch <= 18446744073709551608 && a != 0 && b != 0 && out_a != 0 && out_b != 0 && Zlength(A)==batch+7 && Zlength(B)==batch+7 && vsl_ok(QS8_VLMAX,vf) && -128 <= azp && azp <= 127 && -128 <= bzp && bzp <= 127 && -2097152 <= am && am <= 2097152 && -2097152 <= bm && bm <= 2097152 && 12 <= sh && sh <= 30 && -32768 <= ozp && ozp <= 32767 && -128 <= omin && omin <= 127 && -128 <= omax && omax <= 127 && -2147483648 <= bias && bias <= 2147483647 && CharArray::full(a,batch+7,A) * CharArray::full(b,batch+7,B) * CharArray::full(out_a,batch,qs8_list(azp, bzp, am, bm, sh, ozp, omin, omax,sublist(0,batch,A),sublist(0,batch,B))) * CharArray::full(out_b,batch,qs8_list(azp, bzp, am, bm, sh, ozp, omin, omax,sublist(0,batch,A),sublist(0,batch,B))) * store(&(params->scalar.a_zero_point), char, azp) * store(&(params->scalar.b_zero_point), char, bzp) * store(&(params->scalar.bias), int, bias) * store(&(params->scalar.a_multiplier), int, am) * store(&(params->scalar.b_multiplier), int, bm) * store(&(params->scalar.shift), int, sh) * store(&(params->scalar.output_zero_point), short, ozp) * store(&(params->scalar.output_min), char, omin) * store(&(params->scalar.output_max), char, omax) */
  for (size_t i = 0; i < batch; i++) {
    if (out_a[i] != out_b[i]) return 0;
  }
  return 1;
}
