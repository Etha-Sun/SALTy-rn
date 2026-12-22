/* Hardware evidence for the worker-C cross-checks (W10 NaN payload, W09 vsll shift >= 32, W09 vfslide1up vl = 0). */
#include <riscv_vector.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint32_t A[64], B[64], R[64];
#define LD(v, p, n) __riscv_vle32_v_f32m2((const float*)(p), (n))
static float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

int main(void) {
  size_t vl = 1;
  uint32_t INF = 0x7f800000u, NINF = 0xff800000u;
  /* vfadd.vv inf + (-inf), vfadd.vf, vfsub.vf inf - inf, vfrsub.vf (s - a) with a = inf, s = inf, vfmul.vv inf*0, vfmul.vf, vfdiv.vv 0/0 */
  A[0] = INF; B[0] = NINF;
  vfloat32m2_t a = LD(a, A, vl), b = LD(b, B, vl);
  __riscv_vse32_v_f32m2((float*)R, __riscv_vfadd_vv_f32m2(a, b, vl), vl); printf("vfadd_vv inf+(-inf)      = %08x\n", R[0]);
  __riscv_vse32_v_f32m2((float*)R, __riscv_vfadd_vf_f32m2(a, u2f(NINF), vl), vl); printf("vfadd_vf inf+(-inf)      = %08x\n", R[0]);
  __riscv_vse32_v_f32m2((float*)R, __riscv_vfsub_vf_f32m2(a, u2f(INF), vl), vl); printf("vfsub_vf inf-inf         = %08x\n", R[0]);
  __riscv_vse32_v_f32m2((float*)R, __riscv_vfrsub_vf_f32m2(a, u2f(INF), vl), vl); printf("vfrsub_vf inf-inf        = %08x\n", R[0]);
  B[0] = 0;
  b = LD(b, B, vl);
  __riscv_vse32_v_f32m2((float*)R, __riscv_vfmul_vv_f32m2(a, b, vl), vl); printf("vfmul_vv inf*0           = %08x\n", R[0]);
  __riscv_vse32_v_f32m2((float*)R, __riscv_vfmul_vf_f32m2(a, u2f(0), vl), vl); printf("vfmul_vf inf*0           = %08x\n", R[0]);
  A[0] = 0; a = LD(a, A, vl);
  __riscv_vse32_v_f32m2((float*)R, __riscv_vfdiv_vv_f32m2(a, b, vl), vl); printf("vfdiv_vv 0/0             = %08x\n", R[0]);
  /* vsll.vx with shift amounts >= 32 (low 5 bits are used): value 1 */
  for (int k = 0; k < 8; k++) A[k] = 1;
  size_t n = 8;
  vuint32m2_t u = __riscv_vle32_v_u32m2(A, n);
  size_t shifts[] = {31, 32, 33, 63, 64, 65, 100};
  for (int i = 0; i < 7; i++) {
    __riscv_vse32_v_u32m2(R, __riscv_vsll_vx_u32m2(u, shifts[i], n), n);
    printf("vsll_vx 1 << %-3zu         = %08x\n", shifts[i], R[0]);
  }
  /* vfslide1up with vl = 0, tail-undisturbed form: destination must stay unchanged */
  for (int k = 0; k < 8; k++) { A[k] = 0x3f800000u + k; B[k] = 0x40000000u + k; }
  vfloat32m2_t vd = LD(vd, A, n), vs = LD(vs, B, n);
  vfloat32m2_t r0 = __riscv_vfslide1up_vf_f32m2_tu(vd, vs, 5.0f, 0);
  __riscv_vse32_v_f32m2((float*)R, r0, n);
  int same = 1;
  for (int k = 0; k < 8; k++) if (R[k] != A[k]) same = 0;
  printf("vfslide1up_vf_tu vl=0: destination unchanged = %d (R[0]=%08x)\n", same, R[0]);
  vfloat32m2_t r1 = __riscv_vfslide1up_vf_f32m2_tu(vd, vs, 5.0f, 1);
  __riscv_vse32_v_f32m2((float*)R, r1, n);
  printf("vfslide1up_vf_tu vl=1: R[0]=%08x R[1]=%08x (want 40a00000, %08x)\n", R[0], R[1], A[1]);
  return 0;
}
