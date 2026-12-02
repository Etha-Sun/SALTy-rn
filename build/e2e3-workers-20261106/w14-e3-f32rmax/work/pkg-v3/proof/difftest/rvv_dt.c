/* Differential test of contracts/rvv/RvvLanes.v against the real RVV 1.0 instructions (qemu-riscv64, VLEN given in argv[1]).
   Environment: frm = RNE.  N = VLEN/4 lanes of e32m8, N1 = VLEN/32 lanes of e32m1.
   Each line: TAG numbers... (decimal 32-bit patterns). */
#include <riscv_vector.h>
#include <stdlib.h>
#include "pool.h"

static uint32_t b_of(float f) { uint32_t b; memcpy(&b, &f, 4); return b; }
#define MAXN 128

int main(int argc, char** argv) {
  int vlen = atoi(argv[1]);
  int N = vlen / 4, N1 = vlen / 32;
  static uint32_t L[MAXN], Y[MAXN], R[MAXN], B[MAXN];
  if ((int)__riscv_vsetvlmax_e32m8() != N || (int)__riscv_vsetvlmax_e32m1() != N1) { fprintf(stderr, "VLEN mismatch\n"); return 2; }
  for (int it = 0; it < 4 * N + 600; it++) {
    int avl = it < 3 * N + 3 ? it + 1 : 1 + (int)(rnd() % (4 * N));
    printf("VSETVL %d %d\n", avl, (int)__riscv_vsetvl_e32m8((size_t)avl));
  }
  for (int it = 0; it < 500; it++) {
    for (int k = 0; k < N; k++) L[k] = pick();
    int vl = it < N + 1 ? it : (int)(rnd() % (N + 1));
    vfloat32m8_t v = __riscv_vle32_v_f32m8((const float*)L, (size_t)vl);
    __riscv_vse32_v_f32m8((float*)R, v, (size_t)N);
    printf("VLE %d", vl); for (int k = 0; k < N; k++) printf(" %u", L[k]); for (int k = 0; k < N; k++) printf(" %u", R[k]); printf("\n");
  }
  for (int it = 0; it < 400; it++) {
    for (int k = 0; k < N1; k++) L[k] = pick();
    vfloat32m1_t v = __riscv_vle32_v_f32m1((const float*)L, 1);
    __riscv_vse32_v_f32m1((float*)R, v, (size_t)N1);
    printf("VLE1 %u %u\n", L[0], R[0]);
  }
  for (int it = 0; it < 500; it++) {
    for (int k = 0; k < N; k++) { L[k] = pick(); Y[k] = pick(); }
    int vl = it < N + 1 ? it : (int)(rnd() % (N + 1));
    vfloat32m8_t m = __riscv_vle32_v_f32m8((const float*)L, (size_t)N);
    vfloat32m8_t y = __riscv_vle32_v_f32m8((const float*)Y, (size_t)N);
    vfloat32m8_t r = __riscv_vfmax_vv_f32m8_tu(m, m, y, (size_t)vl);
    __riscv_vse32_v_f32m8((float*)R, r, (size_t)N);
    printf("VMAXTU %d", vl);
    for (int k = 0; k < N; k++) printf(" %u", L[k]);
    for (int k = 0; k < N; k++) printf(" %u", Y[k]);
    for (int k = 0; k < N; k++) printf(" %u", R[k]);
    printf("\n");
  }
  for (int it = 0; it < 800; it++) {
    for (int k = 0; k < N; k++) L[k] = pick();
    for (int k = 0; k < N1; k++) B[k] = pick();
    int avl = it < 3 * N + 3 ? it + 1 : 1 + (int)(rnd() % (4 * N));
    vfloat32m8_t v = __riscv_vle32_v_f32m8((const float*)L, (size_t)N);
    vfloat32m1_t s = __riscv_vle32_v_f32m1((const float*)B, (size_t)N1);
    vfloat32m1_t r = __riscv_vfredmax_vs_f32m8_f32m1(v, s, (size_t)avl);
    float f = __riscv_vfmv_f_s_f32m1_f32(r);
    printf("RED %d %d", avl, (int)__riscv_vsetvl_e32m8((size_t)avl));
    for (int k = 0; k < N; k++) printf(" %u", L[k]);
    printf(" %u %u\n", B[0], b_of(f));
  }
  for (int it = 0; it < 400; it++) {
    for (int k = 0; k < N1; k++) B[k] = pick();
    vfloat32m1_t s = __riscv_vle32_v_f32m1((const float*)B, (size_t)N1);
    printf("VMVFS %u %u\n", B[0], b_of(__riscv_vfmv_f_s_f32m1_f32(s)));
  }
  return 0;
}
