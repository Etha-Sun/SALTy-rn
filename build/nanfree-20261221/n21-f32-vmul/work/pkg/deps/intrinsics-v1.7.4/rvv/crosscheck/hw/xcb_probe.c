/* Cross-check worker B: hardware results for the concrete disagreements W07/W08/W22 (NaN payload) and for vfcvt.f.x.v.
 * Every line: operation, operands (bit patterns), result bit pattern. */
#include <riscv_vector.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

int main(void) {
  uint32_t a[16] = {0x7f800000u, 0x7f800000u, 0x7fc00001u, 0x7f800001u, 0xffc12345u, 0x00000000u, 0x7fc00000u, 0x3f800000u};
  uint32_t r[16];
  size_t vl = 8;
  vfloat32m4_t va = __riscv_vle32_v_f32m4((const float*)a, vl);
  /* vfmul.vf: x * 0.0 and x * 1.0 */
  vfloat32m4_t m = __riscv_vfmul_vf_f32m4(va, 0.0f, vl);
  __riscv_vse32_v_f32m4((float*)r, m, vl);
  for (int i = 0; i < 8; i++) printf("vfmul_vf   %08x * 00000000 = %08x\n", a[i], r[i]);
  m = __riscv_vfmul_vf_f32m4(va, 1.0f, vl);
  __riscv_vse32_v_f32m4((float*)r, m, vl);
  for (int i = 0; i < 8; i++) printf("vfmul_vf   %08x * 3f800000 = %08x\n", a[i], r[i]);
  /* vfadd.vf: x + (-inf) */
  m = __riscv_vfadd_vf_f32m4(va, u2f(0xff800000u), vl);
  __riscv_vse32_v_f32m4((float*)r, m, vl);
  for (int i = 0; i < 8; i++) printf("vfadd_vf   %08x + ff800000 = %08x\n", a[i], r[i]);
  /* vfadd.vv / vfsub.vv: x op x */
  m = __riscv_vfadd_vv_f32m4(va, va, vl);
  __riscv_vse32_v_f32m4((float*)r, m, vl);
  for (int i = 0; i < 8; i++) printf("vfadd_vv   %08x + %08x = %08x\n", a[i], a[i], r[i]);
  m = __riscv_vfsub_vv_f32m4(va, va, vl);
  __riscv_vse32_v_f32m4((float*)r, m, vl);
  for (int i = 0; i < 8; i++) printf("vfsub_vv   %08x - %08x = %08x\n", a[i], a[i], r[i]);
  m = __riscv_vfmul_vv_f32m4(va, va, vl);
  __riscv_vse32_v_f32m4((float*)r, m, vl);
  for (int i = 0; i < 8; i++) printf("vfmul_vv   %08x * %08x = %08x\n", a[i], a[i], r[i]);
  /* vfmax.vf / vfmin.vf with a NaN scalar (both NaN) and with a finite scalar */
  m = __riscv_vfmax_vf_f32m4(va, u2f(0x7fc00123u), vl);
  __riscv_vse32_v_f32m4((float*)r, m, vl);
  for (int i = 0; i < 8; i++) printf("vfmax_vf   max(%08x, 7fc00123) = %08x\n", a[i], r[i]);
  m = __riscv_vfmin_vf_f32m4(va, u2f(0x7fc00123u), vl);
  __riscv_vse32_v_f32m4((float*)r, m, vl);
  for (int i = 0; i < 8; i++) printf("vfmin_vf   min(%08x, 7fc00123) = %08x\n", a[i], r[i]);
  m = __riscv_vfmax_vf_f32m4(va, 1.0f, vl);
  __riscv_vse32_v_f32m4((float*)r, m, vl);
  for (int i = 0; i < 8; i++) printf("vfmax_vf   max(%08x, 3f800000) = %08x\n", a[i], r[i]);
  m = __riscv_vfmin_vf_f32m4(va, 1.0f, vl);
  __riscv_vse32_v_f32m4((float*)r, m, vl);
  for (int i = 0; i < 8; i++) printf("vfmin_vf   min(%08x, 3f800000) = %08x\n", a[i], r[i]);
  /* vfcvt.f.x.v: integers, including 0 and large values */
  int32_t ia[16] = {0, 1, -1, 16777217, -16777217, 2147483647, (int32_t)0x80000000, 16777219, 33554435, -33554435, 123456789, 0x7fffff80, 0x7fffffc0, 0x7fffffbf, 0, 0};
  vint32m4_t vi = __riscv_vle32_v_i32m4(ia, 16);
  vfloat32m4_t cf = __riscv_vfcvt_f_x_v_f32m4(vi, 16);
  __riscv_vse32_v_f32m4((float*)r, cf, 16);
  for (int i = 0; i < 14; i++) printf("vfcvt_f_x  %d = %08x\n", ia[i], r[i]);
  return 0;
}
