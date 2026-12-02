// Differential-test driver for the RVV memory / vsetvl intrinsics of the QCP contracts (RvvLists.v: vle32_list, vse32_list;
// Vsetvl.v: vsetvl_rel).  Runs at any VLEN (e32, LMUL=2; N = VLMAX lanes).  Output lines (hex u32 words, counts decimal):
//   vsetvl <N> <avl> <vl>
//   vle32  <vl> <vl source words> <vl register lanes read back>        (source ends exactly at an inaccessible page)
//   vse32  <vl> <vl register words> <vl+4 destination words>           (destination pre-filled with 0xdeadbeef)
//   vse32g <vl> <vl register words> <vl destination words>             (destination ends exactly at an inaccessible page)
#include <riscv_vector.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

static uint32_t rng;
static uint32_t nxt(void) { rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5; return rng; }
static const uint32_t SPEC[] = {0x00000000, 0x80000000, 0x3F800000, 0xBF800000, 0x7FC00000, 0xFFC00000, 0x7F800001, 0xFF800001,
                                0x7F800000, 0xFF800000, 0x00000001, 0x007FFFFF, 0x7F7FFFFF, 0xFFFFFFFF, 0x7FFFFFFF};
static uint32_t word(void) {
  uint32_t r = nxt();
  return (r & 3) == 0 ? SPEC[(r >> 8) % (sizeof SPEC / sizeof SPEC[0])] : nxt();
}

int main(void) {
  size_t N = __riscv_vsetvl_e32m2(1u << 30);
  long pg = sysconf(_SC_PAGESIZE);
  uint8_t* base = mmap(0, 2 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (base == MAP_FAILED || mprotect(base + pg, pg, PROT_NONE)) return 2;
  uint32_t* end = (uint32_t*) (base + pg);

  static const size_t HUGE_AVL[] = {1000, 4096, (size_t) 1 << 31, ((size_t) 1 << 32) + 5, ((size_t) 1 << 40) + 3};
  for (size_t avl = 1; avl <= 2 * N + 3; avl++) printf("vsetvl %zu %zu %zu\n", N, avl, (size_t) __riscv_vsetvl_e32m2(avl));
  for (size_t k = 0; k < sizeof HUGE_AVL / sizeof HUGE_AVL[0]; k++)
    printf("vsetvl %zu %zu %zu\n", N, HUGE_AVL[k], (size_t) __riscv_vsetvl_e32m2(HUGE_AVL[k]));

  for (size_t vl = 1; vl <= N; vl++) {
    for (int rep = 0; rep < 4; rep++) {
      rng = 0x9E3779B9u * (uint32_t) (vl * 8 + rep + 1);
      uint32_t src_w[64], buf[64], out[64];
      for (size_t i = 0; i < vl; i++) src_w[i] = word();
      uint32_t* src = end - vl;
      memcpy(src, src_w, vl * 4);
      size_t got = __riscv_vsetvl_e32m2(vl);
      if (got != vl) return 3;
      vfloat32m2_t r = __riscv_vle32_v_f32m2((const float*) src, vl);
      __riscv_vse32_v_u32m2(buf, __riscv_vreinterpret_v_f32m2_u32m2(r), vl);
      printf("vle32 %zu", vl);
      for (size_t i = 0; i < vl; i++) printf(" %08x", src_w[i]);
      for (size_t i = 0; i < vl; i++) printf(" %08x", buf[i]);
      printf("\n");

      uint32_t reg_w[64];
      for (size_t i = 0; i < vl; i++) reg_w[i] = word();
      vfloat32m2_t v = __riscv_vreinterpret_v_u32m2_f32m2(__riscv_vle32_v_u32m2(reg_w, vl));
      for (size_t i = 0; i < vl + 4; i++) out[i] = 0xdeadbeefu;
      __riscv_vse32_v_f32m2((float*) out, v, vl);
      printf("vse32 %zu", vl);
      for (size_t i = 0; i < vl; i++) printf(" %08x", reg_w[i]);
      for (size_t i = 0; i < vl + 4; i++) printf(" %08x", out[i]);
      printf("\n");

      uint32_t* dst = end - vl;
      __riscv_vse32_v_f32m2((float*) dst, v, vl);
      printf("vse32g %zu", vl);
      for (size_t i = 0; i < vl; i++) printf(" %08x", reg_w[i]);
      for (size_t i = 0; i < vl; i++) printf(" %08x", dst[i]);
      printf("\n");
    }
  }
  return 0;
}
