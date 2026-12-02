#include "../../../shim/neon/frontend.h"

typedef int8x16_t xnn_simd_s8_t;
#define xnn_simd_size_s8 16
#define xnn_simd_bytes_s8 (xnn_simd_size_s8 * sizeof(int8_t))

static XNN_INLINE xnn_simd_s8_t xnn_set1_s8(int8_t v)
/*@ Require -128 <= v && v <= 127 && emp
    Ensure store(&(__return.s0),char,v) * store(&(__return.s1),char,v) * store(&(__return.s2),char,v) * store(&(__return.s3),char,v) * store(&(__return.s4),char,v) * store(&(__return.s5),char,v) * store(&(__return.s6),char,v) * store(&(__return.s7),char,v) * store(&(__return.s8),char,v) * store(&(__return.s9),char,v) * store(&(__return.s10),char,v) * store(&(__return.s11),char,v) * store(&(__return.s12),char,v) * store(&(__return.s13),char,v) * store(&(__return.s14),char,v) * store(&(__return.s15),char,v) */
{ return vdupq_n_s8(v); }

static XNN_INLINE xnn_simd_s8_t xnn_loadu_s8(const int8_t* ptr)
/*@ With (base:Z) (count:Z) (idx:Z) (L:list Z)
    Require 0 <= idx && idx + 16 <= count && ptr == base + idx && CharArray::full(base, count, L)
    Ensure CharArray::full(base, count, L) * store(&(__return.s0),char,L[idx + 0]) * store(&(__return.s1),char,L[idx + 1]) * store(&(__return.s2),char,L[idx + 2]) * store(&(__return.s3),char,L[idx + 3]) * store(&(__return.s4),char,L[idx + 4]) * store(&(__return.s5),char,L[idx + 5]) * store(&(__return.s6),char,L[idx + 6]) * store(&(__return.s7),char,L[idx + 7]) * store(&(__return.s8),char,L[idx + 8]) * store(&(__return.s9),char,L[idx + 9]) * store(&(__return.s10),char,L[idx + 10]) * store(&(__return.s11),char,L[idx + 11]) * store(&(__return.s12),char,L[idx + 12]) * store(&(__return.s13),char,L[idx + 13]) * store(&(__return.s14),char,L[idx + 14]) * store(&(__return.s15),char,L[idx + 15]) */
{
  return vld1q_s8(ptr) /*@ where base=base,count=count,idx=idx,L=L */;
}

static XNN_INLINE xnn_simd_s8_t xnn_max_s8(xnn_simd_s8_t a, xnn_simd_s8_t b)
/*@ With (a0:Z) (a1:Z) (a2:Z) (a3:Z) (a4:Z) (a5:Z) (a6:Z) (a7:Z) (a8:Z) (a9:Z) (a10:Z) (a11:Z) (a12:Z) (a13:Z) (a14:Z) (a15:Z) (b0:Z) (b1:Z) (b2:Z) (b3:Z) (b4:Z) (b5:Z) (b6:Z) (b7:Z) (b8:Z) (b9:Z) (b10:Z) (b11:Z) (b12:Z) (b13:Z) (b14:Z) (b15:Z)
    Require store(&(a.s0),char,a0) * store(&(a.s1),char,a1) * store(&(a.s2),char,a2) * store(&(a.s3),char,a3) * store(&(a.s4),char,a4) * store(&(a.s5),char,a5) * store(&(a.s6),char,a6) * store(&(a.s7),char,a7) * store(&(a.s8),char,a8) * store(&(a.s9),char,a9) * store(&(a.s10),char,a10) * store(&(a.s11),char,a11) * store(&(a.s12),char,a12) * store(&(a.s13),char,a13) * store(&(a.s14),char,a14) * store(&(a.s15),char,a15) * store(&(b.s0),char,b0) * store(&(b.s1),char,b1) * store(&(b.s2),char,b2) * store(&(b.s3),char,b3) * store(&(b.s4),char,b4) * store(&(b.s5),char,b5) * store(&(b.s6),char,b6) * store(&(b.s7),char,b7) * store(&(b.s8),char,b8) * store(&(b.s9),char,b9) * store(&(b.s10),char,b10) * store(&(b.s11),char,b11) * store(&(b.s12),char,b12) * store(&(b.s13),char,b13) * store(&(b.s14),char,b14) * store(&(b.s15),char,b15)
    Ensure store(&(__return.s0),char,zmax(a0, b0)) * store(&(__return.s1),char,zmax(a1, b1)) * store(&(__return.s2),char,zmax(a2, b2)) * store(&(__return.s3),char,zmax(a3, b3)) * store(&(__return.s4),char,zmax(a4, b4)) * store(&(__return.s5),char,zmax(a5, b5)) * store(&(__return.s6),char,zmax(a6, b6)) * store(&(__return.s7),char,zmax(a7, b7)) * store(&(__return.s8),char,zmax(a8, b8)) * store(&(__return.s9),char,zmax(a9, b9)) * store(&(__return.s10),char,zmax(a10, b10)) * store(&(__return.s11),char,zmax(a11, b11)) * store(&(__return.s12),char,zmax(a12, b12)) * store(&(__return.s13),char,zmax(a13, b13)) * store(&(__return.s14),char,zmax(a14, b14)) * store(&(__return.s15),char,zmax(a15, b15)) */
{
  return vmaxq_s8(a, b) /*@ where a=&a,b=&b */;
}

static XNN_INLINE int8_t xnn_reduce_max_s8(xnn_simd_s8_t a)
/*@ With (a0:Z) (a1:Z) (a2:Z) (a3:Z) (a4:Z) (a5:Z) (a6:Z) (a7:Z) (a8:Z) (a9:Z) (a10:Z) (a11:Z) (a12:Z) (a13:Z) (a14:Z) (a15:Z)
    Require -128 <= a0 && a0 <= 127 && -128 <= a1 && a1 <= 127 && -128 <= a2 && a2 <= 127 && -128 <= a3 && a3 <= 127 && -128 <= a4 && a4 <= 127 && -128 <= a5 && a5 <= 127 && -128 <= a6 && a6 <= 127 && -128 <= a7 && a7 <= 127 && -128 <= a8 && a8 <= 127 && -128 <= a9 && a9 <= 127 && -128 <= a10 && a10 <= 127 && -128 <= a11 && a11 <= 127 && -128 <= a12 && a12 <= 127 && -128 <= a13 && a13 <= 127 && -128 <= a14 && a14 <= 127 && -128 <= a15 && a15 <= 127 && store(&(a.s0),char,a0) * store(&(a.s1),char,a1) * store(&(a.s2),char,a2) * store(&(a.s3),char,a3) * store(&(a.s4),char,a4) * store(&(a.s5),char,a5) * store(&(a.s6),char,a6) * store(&(a.s7),char,a7) * store(&(a.s8),char,a8) * store(&(a.s9),char,a9) * store(&(a.s10),char,a10) * store(&(a.s11),char,a11) * store(&(a.s12),char,a12) * store(&(a.s13),char,a13) * store(&(a.s14),char,a14) * store(&(a.s15),char,a15)
    Ensure __return == zmax(zmax(zmax(zmax(a0, a1), zmax(a2, a3)), zmax(zmax(a4, a5), zmax(a6, a7))), zmax(zmax(zmax(a8, a9), zmax(a10, a11)), zmax(zmax(a12, a13), zmax(a14, a15)))) */
{
  int8x8_t max0 = vpmax_s8(vget_low_s8(a), vget_high_s8(a));
  max0 = vpmax_s8(max0, max0);
  max0 = vpmax_s8(max0, max0);
  max0 = vpmax_s8(max0, max0);

  return vget_lane_s8(max0, 0);
}

void xnn_s8_rmax_ukernel__neon_u32_acc2(
    size_t batch,
    const int8_t* input,
    int8_t* output,
    const void* params)
/*@ With (A : list Z) (Init : Z)
    Require 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&
            -128 <= Init && Init <= 127 &&
            CharArray::full(input, batch, A) * store(output, char, Init)
    Ensure CharArray::full(input@pre, batch@pre, A) *
           store(output@pre, char, rmax_values(Init, batch@pre, A)) */
{
  assert(batch != 0);
  /*@ Assert 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&
      batch == batch@pre && input == input@pre && output == output@pre && params == params@pre &&
      -128 <= Init && Init <= 127 && int8_list(A, batch) && batch % sizeof(char) == 0 &&
      CharArray::full(input, batch, A) * store(output, char, Init) */
  assert(batch % sizeof(int8_t) == 0);
  assert(input != NULL);
  assert(output != NULL);
  assert(xnn_simd_size_s8 == 16);
  /*@ Assert 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&
      batch == batch@pre && input == input@pre && output == output@pre && params == params@pre &&
      -128 <= Init && Init <= 127 && int8_list(A, batch) &&
      CharArray::full(input, batch, A) * store(pointer_offset(output, 0, char), char, Init) */

  xnn_simd_s8_t vmax0 = xnn_set1_s8(output[0]);
  xnn_simd_s8_t vmax1 = vmax0;

  /*@ Inv Assert exists (V0:list Z) (V1:list Z), 0 < batch@pre && batch@pre <= 9223372036854775807 && input@pre != 0 && output@pre != 0 && -128 <= Init && Init <= 127 && int8_list(A, batch@pre) && output == output@pre && params == params@pre && 0 <= batch && batch <= batch@pre && input == input@pre + (batch@pre - batch) &&
      lane_inv(Init, A, batch@pre - batch, 32, 0, V0) && lane_inv(Init, A, batch@pre - batch, 32, 16, V1) &&
      CharArray::full(input@pre, batch@pre, A) * store(output, char, Init) * store(&(vmax0.s0),char,V0[0]) * store(&(vmax0.s1),char,V0[1]) * store(&(vmax0.s2),char,V0[2]) * store(&(vmax0.s3),char,V0[3]) * store(&(vmax0.s4),char,V0[4]) * store(&(vmax0.s5),char,V0[5]) * store(&(vmax0.s6),char,V0[6]) * store(&(vmax0.s7),char,V0[7]) * store(&(vmax0.s8),char,V0[8]) * store(&(vmax0.s9),char,V0[9]) * store(&(vmax0.s10),char,V0[10]) * store(&(vmax0.s11),char,V0[11]) * store(&(vmax0.s12),char,V0[12]) * store(&(vmax0.s13),char,V0[13]) * store(&(vmax0.s14),char,V0[14]) * store(&(vmax0.s15),char,V0[15]) * store(&(vmax1.s0),char,V1[0]) * store(&(vmax1.s1),char,V1[1]) * store(&(vmax1.s2),char,V1[2]) * store(&(vmax1.s3),char,V1[3]) * store(&(vmax1.s4),char,V1[4]) * store(&(vmax1.s5),char,V1[5]) * store(&(vmax1.s6),char,V1[6]) * store(&(vmax1.s7),char,V1[7]) * store(&(vmax1.s8),char,V1[8]) * store(&(vmax1.s9),char,V1[9]) * store(&(vmax1.s10),char,V1[10]) * store(&(vmax1.s11),char,V1[11]) * store(&(vmax1.s12),char,V1[12]) * store(&(vmax1.s13),char,V1[13]) * store(&(vmax1.s14),char,V1[14]) * store(&(vmax1.s15),char,V1[15]) */
  for (; batch >= 32 * sizeof(int8_t); batch -= 32 * sizeof(int8_t)) {
    xnn_simd_s8_t vt0 = xnn_loadu_s8(input + 0 * xnn_simd_size_s8) /*@ where base=input@pre,count=batch@pre,idx=input-input@pre+0*16,L=A */;
    xnn_simd_s8_t vt1 = xnn_loadu_s8(input + 1 * xnn_simd_size_s8) /*@ where base=input@pre,count=batch@pre,idx=input-input@pre+1*16,L=A */;
    input += 2 * xnn_simd_size_s8;

    vmax0 = xnn_max_s8(vmax0, vt0) /*@ where a=&vmax0,b=&vt0 */;
    vmax1 = xnn_max_s8(vmax1, vt1) /*@ where a=&vmax1,b=&vt1 */;
  }
  vmax0 = xnn_max_s8(vmax0, vmax1) /*@ where a=&vmax0,b=&vmax1 */;

  /*@ Inv Assert exists (V0:list Z) (V1:list Z), 0 < batch@pre && batch@pre <= 9223372036854775807 && input@pre != 0 && output@pre != 0 && -128 <= Init && Init <= 127 && int8_list(A, batch@pre) && output == output@pre && params == params@pre && 0 <= batch && batch <= batch@pre && input == input@pre + (batch@pre - batch) &&
      lane_inv(Init, A, batch@pre - batch, 16, 0, V0) &&
      CharArray::full(input@pre, batch@pre, A) * store(output, char, Init) * store(&(vmax0.s0),char,V0[0]) * store(&(vmax0.s1),char,V0[1]) * store(&(vmax0.s2),char,V0[2]) * store(&(vmax0.s3),char,V0[3]) * store(&(vmax0.s4),char,V0[4]) * store(&(vmax0.s5),char,V0[5]) * store(&(vmax0.s6),char,V0[6]) * store(&(vmax0.s7),char,V0[7]) * store(&(vmax0.s8),char,V0[8]) * store(&(vmax0.s9),char,V0[9]) * store(&(vmax0.s10),char,V0[10]) * store(&(vmax0.s11),char,V0[11]) * store(&(vmax0.s12),char,V0[12]) * store(&(vmax0.s13),char,V0[13]) * store(&(vmax0.s14),char,V0[14]) * store(&(vmax0.s15),char,V0[15]) * store(&(vmax1.s0),char,V1[0]) * store(&(vmax1.s1),char,V1[1]) * store(&(vmax1.s2),char,V1[2]) * store(&(vmax1.s3),char,V1[3]) * store(&(vmax1.s4),char,V1[4]) * store(&(vmax1.s5),char,V1[5]) * store(&(vmax1.s6),char,V1[6]) * store(&(vmax1.s7),char,V1[7]) * store(&(vmax1.s8),char,V1[8]) * store(&(vmax1.s9),char,V1[9]) * store(&(vmax1.s10),char,V1[10]) * store(&(vmax1.s11),char,V1[11]) * store(&(vmax1.s12),char,V1[12]) * store(&(vmax1.s13),char,V1[13]) * store(&(vmax1.s14),char,V1[14]) * store(&(vmax1.s15),char,V1[15]) */
  for (; batch >= xnn_simd_bytes_s8; batch -= xnn_simd_bytes_s8) {
    xnn_simd_s8_t vt = xnn_loadu_s8(input) /*@ where base=input@pre,count=batch@pre,idx=input-input@pre,L=A */;
    input += xnn_simd_size_s8;

    vmax0 = xnn_max_s8(vmax0, vt) /*@ where a=&vmax0,b=&vt */;
  }

  int8_t max0 = xnn_reduce_max_s8(vmax0) /*@ where a=&vmax0 */;
  /*@ Assert exists (V0:list Z) (V1:list Z), 0 < batch@pre && batch@pre <= 9223372036854775807 && input@pre != 0 && output@pre != 0 && -128 <= Init && Init <= 127 && int8_list(A, batch@pre) && output == output@pre && params == params@pre && 0 <= batch && batch <= batch@pre && input == input@pre + (batch@pre - batch) &&
      max0 == rmax_values(Init, batch@pre - batch, A) && -128 <= max0 && max0 <= 127 &&
      CharArray::full(input@pre, batch@pre, A) * store(output, char, Init) * store(&(vmax0.s0),char,V0[0]) * store(&(vmax0.s1),char,V0[1]) * store(&(vmax0.s2),char,V0[2]) * store(&(vmax0.s3),char,V0[3]) * store(&(vmax0.s4),char,V0[4]) * store(&(vmax0.s5),char,V0[5]) * store(&(vmax0.s6),char,V0[6]) * store(&(vmax0.s7),char,V0[7]) * store(&(vmax0.s8),char,V0[8]) * store(&(vmax0.s9),char,V0[9]) * store(&(vmax0.s10),char,V0[10]) * store(&(vmax0.s11),char,V0[11]) * store(&(vmax0.s12),char,V0[12]) * store(&(vmax0.s13),char,V0[13]) * store(&(vmax0.s14),char,V0[14]) * store(&(vmax0.s15),char,V0[15]) * store(&(vmax1.s0),char,V1[0]) * store(&(vmax1.s1),char,V1[1]) * store(&(vmax1.s2),char,V1[2]) * store(&(vmax1.s3),char,V1[3]) * store(&(vmax1.s4),char,V1[4]) * store(&(vmax1.s5),char,V1[5]) * store(&(vmax1.s6),char,V1[6]) * store(&(vmax1.s7),char,V1[7]) * store(&(vmax1.s8),char,V1[8]) * store(&(vmax1.s9),char,V1[9]) * store(&(vmax1.s10),char,V1[10]) * store(&(vmax1.s11),char,V1[11]) * store(&(vmax1.s12),char,V1[12]) * store(&(vmax1.s13),char,V1[13]) * store(&(vmax1.s14),char,V1[14]) * store(&(vmax1.s15),char,V1[15]) */

  if XNN_UNLIKELY(batch != 0) {
    do {
      /*@ Assert exists (V0:list Z) (V1:list Z), 0 < batch@pre && batch@pre <= 9223372036854775807 && input@pre != 0 && output@pre != 0 && -128 <= Init && Init <= 127 && int8_list(A, batch@pre) && output == output@pre && params == params@pre && 0 <= batch && batch <= batch@pre && input == input@pre + (batch@pre - batch) &&
      batch != 0 && max0 == rmax_values(Init, batch@pre - batch, A) && -128 <= max0 && max0 <= 127 &&
      CharArray::missing_i(input@pre, batch@pre - batch, 0, batch@pre, A) * store(input, char, A[batch@pre - batch]) * store(output, char, Init) * store(&(vmax0.s0),char,V0[0]) * store(&(vmax0.s1),char,V0[1]) * store(&(vmax0.s2),char,V0[2]) * store(&(vmax0.s3),char,V0[3]) * store(&(vmax0.s4),char,V0[4]) * store(&(vmax0.s5),char,V0[5]) * store(&(vmax0.s6),char,V0[6]) * store(&(vmax0.s7),char,V0[7]) * store(&(vmax0.s8),char,V0[8]) * store(&(vmax0.s9),char,V0[9]) * store(&(vmax0.s10),char,V0[10]) * store(&(vmax0.s11),char,V0[11]) * store(&(vmax0.s12),char,V0[12]) * store(&(vmax0.s13),char,V0[13]) * store(&(vmax0.s14),char,V0[14]) * store(&(vmax0.s15),char,V0[15]) * store(&(vmax1.s0),char,V1[0]) * store(&(vmax1.s1),char,V1[1]) * store(&(vmax1.s2),char,V1[2]) * store(&(vmax1.s3),char,V1[3]) * store(&(vmax1.s4),char,V1[4]) * store(&(vmax1.s5),char,V1[5]) * store(&(vmax1.s6),char,V1[6]) * store(&(vmax1.s7),char,V1[7]) * store(&(vmax1.s8),char,V1[8]) * store(&(vmax1.s9),char,V1[9]) * store(&(vmax1.s10),char,V1[10]) * store(&(vmax1.s11),char,V1[11]) * store(&(vmax1.s12),char,V1[12]) * store(&(vmax1.s13),char,V1[13]) * store(&(vmax1.s14),char,V1[14]) * store(&(vmax1.s15),char,V1[15]) */
      const int8_t vt = *input; input += 1;

      max0 = vt > max0 ? vt : max0;
      batch -= 1;  /* R15: moved from the do-while condition */
    } /*@ Inv Assert exists (V0:list Z) (V1:list Z), 0 < batch@pre && batch@pre <= 9223372036854775807 && input@pre != 0 && output@pre != 0 && -128 <= Init && Init <= 127 && int8_list(A, batch@pre) && output == output@pre && params == params@pre && 0 <= batch && batch <= batch@pre && input == input@pre + (batch@pre - batch) &&
      batch < batch@pre && max0 == rmax_values(Init, batch@pre - batch, A) && -128 <= max0 && max0 <= 127 &&
      CharArray::full(input@pre, batch@pre, A) * store(output, char, Init) * store(&(vmax0.s0),char,V0[0]) * store(&(vmax0.s1),char,V0[1]) * store(&(vmax0.s2),char,V0[2]) * store(&(vmax0.s3),char,V0[3]) * store(&(vmax0.s4),char,V0[4]) * store(&(vmax0.s5),char,V0[5]) * store(&(vmax0.s6),char,V0[6]) * store(&(vmax0.s7),char,V0[7]) * store(&(vmax0.s8),char,V0[8]) * store(&(vmax0.s9),char,V0[9]) * store(&(vmax0.s10),char,V0[10]) * store(&(vmax0.s11),char,V0[11]) * store(&(vmax0.s12),char,V0[12]) * store(&(vmax0.s13),char,V0[13]) * store(&(vmax0.s14),char,V0[14]) * store(&(vmax0.s15),char,V0[15]) * store(&(vmax1.s0),char,V1[0]) * store(&(vmax1.s1),char,V1[1]) * store(&(vmax1.s2),char,V1[2]) * store(&(vmax1.s3),char,V1[3]) * store(&(vmax1.s4),char,V1[4]) * store(&(vmax1.s5),char,V1[5]) * store(&(vmax1.s6),char,V1[6]) * store(&(vmax1.s7),char,V1[7]) * store(&(vmax1.s8),char,V1[8]) * store(&(vmax1.s9),char,V1[9]) * store(&(vmax1.s10),char,V1[10]) * store(&(vmax1.s11),char,V1[11]) * store(&(vmax1.s12),char,V1[12]) * store(&(vmax1.s13),char,V1[13]) * store(&(vmax1.s14),char,V1[14]) * store(&(vmax1.s15),char,V1[15]) */
    while (batch != 0);
  }

  *output = max0;
}
