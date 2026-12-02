#include <riscv_vector.h>
#include <stdio.h>
#include <string.h>
#include <stdint.h>

int main(void) {
  uint32_t nanbits = 0x7fc00000u;
  float nanv;
  memcpy(&nanv, &nanbits, 4);
  float lo = -128.0f, hi = 127.0f;
  float xs[4] = {nanv, 5.0f, -300.0f, 300.0f};
  float vlo[4] = {lo, lo, lo, lo}, vhi[4] = {hi, hi, hi, hi};
  float r1[4], r2[4], r3[4], r4[4];
  size_t n = 4;
  vfloat32m1_t x = __riscv_vle32_v_f32m1(xs, n);
  vfloat32m1_t l = __riscv_vle32_v_f32m1(vlo, n);
  vfloat32m1_t h = __riscv_vle32_v_f32m1(vhi, n);
  __riscv_vse32_v_f32m1(r1, __riscv_vfmin_vv_f32m1(__riscv_vfmax_vv_f32m1(x, l, n), h, n), n);
  __riscv_vse32_v_f32m1(r2, __riscv_vfmin_vv_f32m1(h, __riscv_vfmax_vv_f32m1(l, x, n), n), n);
  __riscv_vse32_v_f32m1(r3, __riscv_vfmax_vv_f32m1(__riscv_vfmin_vv_f32m1(x, h, n), l, n), n);
  __riscv_vse32_v_f32m1(r4, __riscv_vfmax_vf_f32m1(__riscv_vfmin_vf_f32m1(x, hi, n), lo, n), n);
  for (int i = 0; i < 4; i++)
    printf("x[%d] kernel-order=%g swapped-operands=%g min-then-max=%g vf-min-then-max=%g\n", i, r1[i], r2[i], r3[i], r4[i]);
  return 0;
}
