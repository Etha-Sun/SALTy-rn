/* RVV lane differential-test harness (real RVV intrinsics, run under qemu-riscv64 at VLEN 128/256/512).
   stdin: "<fn> <vl> <ncases>" then ncases lines of 3*L+1 integers: A[L] B[L] M[L] x   (L = VLEN/8 lanes, from vlenb).
   stdout: one line per case: "<fn> r0 r1 ... r_{vl-1}"  (for vse8: the L destination bytes after the store). */
#include <riscv_vector.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static float f_of(int32_t b) { float f; memcpy(&f, &b, 4); return f; }
static int32_t b_of(float f) { int32_t b; memcpy(&b, &f, 4); return b; }

int main(void) {
  size_t L = __riscv_vlenb();
  char fn[64];
  int vl, nc;
  static int32_t A[64], B[64], M[64], R[64];
  static int8_t i8[64], o8[64];
  static int16_t i16[64], o16[64];
  while (scanf("%63s %d %d", fn, &vl, &nc) == 3) {
    for (int c = 0; c < nc; c++) {
      int32_t x;
      for (size_t j = 0; j < L; j++) scanf("%d", &A[j]);
      for (size_t j = 0; j < L; j++) scanf("%d", &B[j]);
      for (size_t j = 0; j < L; j++) scanf("%d", &M[j]);
      scanf("%d", &x);
      if (!strcmp(fn, "vsetvl")) {
        printf("vsetvl %zu\n", __riscv_vsetvl_e8m1((size_t)(uint32_t)x));
        continue;
      }
      size_t n = vl;
      for (size_t j = 0; j < L; j++) R[j] = 0x55555555;
      int out8 = 0, out16 = 0;
      vint32m4_t a = __riscv_vle32_v_i32m4(A, n), b = __riscv_vle32_v_i32m4(B, n);
      vbool8_t m = __riscv_vmsne_vx_i32m4_b8(__riscv_vle32_v_i32m4(M, n), 0, n);
      vfloat32m4_t fa = __riscv_vreinterpret_v_i32m4_f32m4(a), fb = __riscv_vreinterpret_v_i32m4_f32m4(b);
      vint32m4_t r;
      if (!strcmp(fn, "vsext")) {
        for (size_t j = 0; j < L; j++) i8[j] = (int8_t)A[j];
        r = __riscv_vsext_vf4_i32m4(__riscv_vle8_v_i8m1(i8, n), n);
      } else if (!strcmp(fn, "vsub")) r = __riscv_vsub_vx_i32m4(a, x, n);
      else if (!strcmp(fn, "vmul")) r = __riscv_vmul_vv_i32m4(a, b, n);
      else if (!strcmp(fn, "vmslt")) {
        vbool8_t mm = __riscv_vmslt_vx_i32m4_b8(a, x, n);
        r = __riscv_vmerge_vvm_i32m4(__riscv_vmv_v_x_i32m4(0, n), __riscv_vmv_v_x_i32m4(1, n), mm, n);
      } else if (!strcmp(fn, "vmerge")) r = __riscv_vmerge_vvm_i32m4(a, b, m, n);
      else if (!strcmp(fn, "vfmv")) r = __riscv_vreinterpret_v_f32m4_i32m4(__riscv_vfmv_v_f_f32m4(f_of(x), n));
      else if (!strcmp(fn, "vfmerge"))
        r = __riscv_vreinterpret_v_f32m4_i32m4(__riscv_vfmerge_vfm_f32m4(fa, f_of(x), m, n));
      else if (!strcmp(fn, "vfcvt")) r = __riscv_vreinterpret_v_f32m4_i32m4(__riscv_vfcvt_f_x_v_f32m4(a, n));
      else if (!strcmp(fn, "vfmul")) r = __riscv_vreinterpret_v_f32m4_i32m4(__riscv_vfmul_vv_f32m4(fa, fb, n));
      else if (!strcmp(fn, "vfmax")) r = __riscv_vreinterpret_v_f32m4_i32m4(__riscv_vfmax_vf_f32m4(fa, f_of(x), n));
      else if (!strcmp(fn, "vfmin")) r = __riscv_vreinterpret_v_f32m4_i32m4(__riscv_vfmin_vf_f32m4(fa, f_of(x), n));
      else if (!strcmp(fn, "vfadd")) r = __riscv_vreinterpret_v_f32m4_i32m4(__riscv_vfadd_vf_f32m4(fa, f_of(x), n));
      else if (!strcmp(fn, "vnclip16")) {
        vint16m2_t w = __riscv_vnclip_wx_i16m2(a, 0, __RISCV_VXRM_RNU, n);
        __riscv_vse16_v_i16m2(o16, w, n);
        out16 = 1;
        r = a;
      } else if (!strcmp(fn, "vnclip8")) {
        for (size_t j = 0; j < L; j++) i16[j] = (int16_t)A[j];
        vint16m2_t w = __riscv_vle16_v_i16m2(i16, n);
        vint8m1_t q = __riscv_vnclip_wx_i8m1(w, 0, __RISCV_VXRM_RNU, n);
        __riscv_vse8_v_i8m1(o8, q, n);
        out8 = 1;
        r = a;
      } else if (!strcmp(fn, "vle8")) {
        for (size_t j = 0; j < L; j++) i8[j] = (int8_t)A[j];
        vint8m1_t v = __riscv_vle8_v_i8m1(i8, n);
        __riscv_vse8_v_i8m1(o8, v, n);
        out8 = 1;
        r = a;
      } else if (!strcmp(fn, "vse8")) {
        for (size_t j = 0; j < L; j++) { i8[j] = (int8_t)A[j]; o8[j] = (int8_t)B[j]; }
        vint8m1_t v = __riscv_vle8_v_i8m1(i8, L);
        __riscv_vse8_v_i8m1(o8, v, n);
        printf("%s", fn);
        for (size_t j = 0; j < L; j++) printf(" %d", o8[j]);
        printf("\n");
        continue;
      } else {
        fprintf(stderr, "unknown fn %s\n", fn);
        return 2;
      }
      __riscv_vse32_v_i32m4(R, r, n);
      printf("%s", fn);
      for (int j = 0; j < vl; j++) {
        if (out8) printf(" %d", o8[j]);
        else if (out16) printf(" %d", o16[j]);
        else printf(" %d", R[j]);
      }
      printf("\n");
    }
  }
  (void)b_of;
  return 0;
}
