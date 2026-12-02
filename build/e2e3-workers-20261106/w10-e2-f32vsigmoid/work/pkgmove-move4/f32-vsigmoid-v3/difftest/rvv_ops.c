// Differential-test driver for the RVV intrinsics modelled in RvvLanes.v (e32, LMUL=2, strip-mined with vsetvl,
// so the same source runs at VLEN 128/256/512).  Output lines:
//   <op> <in1> <in2> <in3> <result>   (hex u32).  Scalar operand -> in2.  Mask operand -> in3 (0/1).
// Mask-producing ops (vmflt_vf, vmslt_vx) report the mask bit through vmerge_vxm(0, 1, mask).
#include <riscv_vector.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static uint32_t *A, *B, *M;
static size_t L;
static void pr(const char* op, uint32_t a, uint32_t b, uint32_t c, uint32_t r) {
  printf("%s %08x %08x %08x %08x\n", op, a, b, c, r);
}
static float F(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static const uint32_t FSC[] = {0x00000000, 0x80000000, 0x3F800000, 0xBF800000, 0x4B400000, 0x7F7FFFFF, 0x00000001,
                               0x7FC00000, 0x7F800000, 0xFF800000, 0xC2AEAC4F, 0x3EAAAAAB};
static const uint32_t USC[] = {0x80000000, 0, 0xFFFFFFFF, 0x12345678, 0x7FFFFFFF, 1};
static const uint64_t SHSC[] = {0, 1, 23, 31, 32, 33, 55, 63, 0xFFFFFFFFull};
static const int32_t ISC[] = {0, -1, 1, INT32_MIN, INT32_MAX, 12345, -12345};
#define NF (sizeof(FSC) / sizeof(FSC[0]))

#define VV(NAME, EXPR)                                                                    \
  static void run_##NAME(void) {                                                          \
    uint32_t o[3200];                                                                     \
    for (size_t i = 0, vl; i < L; i += vl) {                                              \
      vl = __riscv_vsetvl_e32m2(L - i);                                                   \
      vfloat32m2_t a = __riscv_vle32_v_f32m2((const float*) (A + i), vl);                 \
      vfloat32m2_t b = __riscv_vle32_v_f32m2((const float*) (B + i), vl);                 \
      vfloat32m2_t r = (EXPR);                                                            \
      __riscv_vse32_v_f32m2((float*) (o + i), r, vl);                                     \
    }                                                                                     \
    for (size_t i = 0; i < L; i++) pr(#NAME, A[i], B[i], 0, o[i]);                        \
  }
VV(vfadd_vv, __riscv_vfadd_vv_f32m2(a, b, vl))
VV(vfmul_vv, __riscv_vfmul_vv_f32m2(a, b, vl))
VV(vfdiv_vv, __riscv_vfdiv_vv_f32m2(a, b, vl))

#define VF(NAME, EXPR)                                                                    \
  static void run_##NAME(void) {                                                          \
    uint32_t o[3200];                                                                     \
    for (size_t k = 0; k < NF; k++) {                                                     \
      float s = F(FSC[k]);                                                                \
      for (size_t i = 0, vl; i < L; i += vl) {                                            \
        vl = __riscv_vsetvl_e32m2(L - i);                                                 \
        vfloat32m2_t a = __riscv_vle32_v_f32m2((const float*) (A + i), vl);               \
        vfloat32m2_t r = (EXPR);                                                          \
        __riscv_vse32_v_f32m2((float*) (o + i), r, vl);                                   \
      }                                                                                   \
      for (size_t i = 0; i < L; i++) pr(#NAME, A[i], FSC[k], 0, o[i]);                    \
    }                                                                                     \
  }
VF(vfadd_vf, __riscv_vfadd_vf_f32m2(a, s, vl))
VF(vfsub_vf, __riscv_vfsub_vf_f32m2(a, s, vl))
VF(vfrsub_vf, __riscv_vfrsub_vf_f32m2(a, s, vl))
VF(vfmul_vf, __riscv_vfmul_vf_f32m2(a, s, vl))

static void run_vmflt_vf(void) {
  uint32_t o[3200];
  for (size_t k = 0; k < NF; k++) {
    float s = F(FSC[k]);
    for (size_t i = 0, vl; i < L; i += vl) {
      vl = __riscv_vsetvl_e32m2(L - i);
      vfloat32m2_t a = __riscv_vle32_v_f32m2((const float*) (A + i), vl);
      vbool16_t m = __riscv_vmflt_vf_f32m2_b16(a, s, vl);
      vuint32m2_t z = __riscv_vmv_v_x_u32m2(0, vl);
      __riscv_vse32_v_u32m2(o + i, __riscv_vmerge_vxm_u32m2(z, 1, m, vl), vl);
    }
    for (size_t i = 0; i < L; i++) pr("vmflt_vf", A[i], FSC[k], 0, o[i]);
  }
}

static void run_vor_vx(void) {
  uint32_t o[3200];
  for (size_t k = 0; k < sizeof(USC) / sizeof(USC[0]); k++) {
    for (size_t i = 0, vl; i < L; i += vl) {
      vl = __riscv_vsetvl_e32m2(L - i);
      vuint32m2_t a = __riscv_vle32_v_u32m2(A + i, vl);
      __riscv_vse32_v_u32m2(o + i, __riscv_vor_vx_u32m2(a, USC[k], vl), vl);
    }
    for (size_t i = 0; i < L; i++) pr("vor_vx", A[i], USC[k], 0, o[i]);
  }
}

static void run_vsll_vx(void) {
  uint32_t o[3200];
  for (size_t k = 0; k < sizeof(SHSC) / sizeof(SHSC[0]); k++) {
    for (size_t i = 0, vl; i < L; i += vl) {
      vl = __riscv_vsetvl_e32m2(L - i);
      vuint32m2_t a = __riscv_vle32_v_u32m2(A + i, vl);
      __riscv_vse32_v_u32m2(o + i, __riscv_vsll_vx_u32m2(a, (size_t) SHSC[k], vl), vl);
    }
    for (size_t i = 0; i < L; i++) pr("vsll_vx", A[i], (uint32_t) SHSC[k], 0, o[i]);
  }
}

static void run_vmslt_vx(void) {
  uint32_t o[3200];
  for (size_t k = 0; k < sizeof(ISC) / sizeof(ISC[0]); k++) {
    for (size_t i = 0, vl; i < L; i += vl) {
      vl = __riscv_vsetvl_e32m2(L - i);
      vint32m2_t a = __riscv_vle32_v_i32m2((const int32_t*) (A + i), vl);
      vbool16_t m = __riscv_vmslt_vx_i32m2_b16(a, ISC[k], vl);
      vuint32m2_t z = __riscv_vmv_v_x_u32m2(0, vl);
      __riscv_vse32_v_u32m2(o + i, __riscv_vmerge_vxm_u32m2(z, 1, m, vl), vl);
    }
    for (size_t i = 0; i < L; i++) pr("vmslt_vx", A[i], (uint32_t) ISC[k], 0, o[i]);
  }
}

// mask = (M[i] as i32) < 0, built by vmslt_vx (tested above); the mask bit is recorded from the same scalar rule.
static void run_vfmerge_vfm(void) {
  uint32_t o[3200];
  for (size_t k = 0; k < NF; k++) {
    float s = F(FSC[k]);
    for (size_t i = 0, vl; i < L; i += vl) {
      vl = __riscv_vsetvl_e32m2(L - i);
      vfloat32m2_t a = __riscv_vle32_v_f32m2((const float*) (A + i), vl);
      vint32m2_t mm = __riscv_vle32_v_i32m2((const int32_t*) (M + i), vl);
      vbool16_t m = __riscv_vmslt_vx_i32m2_b16(mm, 0, vl);
      __riscv_vse32_v_f32m2((float*) (o + i), __riscv_vfmerge_vfm_f32m2(a, s, m, vl), vl);
    }
    for (size_t i = 0; i < L; i++) pr("vfmerge_vfm", A[i], FSC[k], (M[i] >> 31) & 1, o[i]);
  }
}

static void run_vmerge_vvm(void) {
  uint32_t o[3200];
  for (size_t i = 0, vl; i < L; i += vl) {
    vl = __riscv_vsetvl_e32m2(L - i);
    vfloat32m2_t a = __riscv_vle32_v_f32m2((const float*) (A + i), vl);
    vfloat32m2_t b = __riscv_vle32_v_f32m2((const float*) (B + i), vl);
    vint32m2_t mm = __riscv_vle32_v_i32m2((const int32_t*) (M + i), vl);
    vbool16_t m = __riscv_vmslt_vx_i32m2_b16(mm, 0, vl);
    __riscv_vse32_v_f32m2((float*) (o + i), __riscv_vmerge_vvm_f32m2(a, b, m, vl), vl);
  }
  for (size_t i = 0; i < L; i++) pr("vmerge_vvm", A[i], B[i], (M[i] >> 31) & 1, o[i]);
}

static void run_reinterpret(void) {
  uint32_t o[3200];
  for (size_t i = 0, vl; i < L; i += vl) {
    vl = __riscv_vsetvl_e32m2(L - i);
    vfloat32m2_t a = __riscv_vle32_v_f32m2((const float*) (A + i), vl);
    __riscv_vse32_v_u32m2(o + i, __riscv_vreinterpret_v_f32m2_u32m2(a), vl);
  }
  for (size_t i = 0; i < L; i++) pr("reinterpret_f32_u32", A[i], 0, 0, o[i]);
  for (size_t i = 0, vl; i < L; i += vl) {
    vl = __riscv_vsetvl_e32m2(L - i);
    vuint32m2_t a = __riscv_vle32_v_u32m2(A + i, vl);
    __riscv_vse32_v_f32m2((float*) (o + i), __riscv_vreinterpret_v_u32m2_f32m2(a), vl);
  }
  for (size_t i = 0; i < L; i++) pr("reinterpret_u32_f32", A[i], 0, 0, o[i]);
  for (size_t i = 0, vl; i < L; i += vl) {
    vl = __riscv_vsetvl_e32m2(L - i);
    vfloat32m2_t a = __riscv_vle32_v_f32m2((const float*) (A + i), vl);
    __riscv_vse32_v_i32m2((int32_t*) (o + i), __riscv_vreinterpret_v_f32m2_i32m2(a), vl);
  }
  for (size_t i = 0; i < L; i++) pr("reinterpret_f32_i32", A[i], 0, 0, o[i]);
}

int main(int argc, char** argv) {
  FILE* f = fopen(argv[1], "rb");
  fseek(f, 0, SEEK_END);
  long bytes = ftell(f);
  fseek(f, 0, SEEK_SET);
  uint32_t* all = malloc(bytes);
  if (fread(all, 1, bytes, f) != (size_t) bytes) return 2;
  fclose(f);
  L = bytes / 12;
  if (L > 3200) return 3;
  A = all;
  B = all + L;
  M = all + 2 * L;
  run_vfadd_vv(); run_vfmul_vv(); run_vfdiv_vv(); run_vfadd_vf(); run_vfsub_vf(); run_vfrsub_vf(); run_vfmul_vf();
  run_vmflt_vf(); run_vor_vx(); run_vsll_vx(); run_vmslt_vx(); run_vfmerge_vfm(); run_vmerge_vvm(); run_reinterpret();
  return 0;
}
