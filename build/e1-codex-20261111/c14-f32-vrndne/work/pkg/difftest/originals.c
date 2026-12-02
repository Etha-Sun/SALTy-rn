#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct xnn_f32_default_params { char unused; };
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (__builtin_expect(!!(x), 0))
#if defined(__aarch64__)
#include <arm_neon.h>
#ifdef LOWERED_NEON_BODY
#include LOWERED_NEON_OPS
#define qcp_assert(c) assert(c)
#include LOWERED_NEON_BODY
#else
#include "../impl/f32-vrndne.A-neon.c"
#endif
#define KERNEL test_neon
#else
#include <riscv_vector.h>
#ifdef LOWERED_RVV_BODY
#include LOWERED_RVV_BODY
#else
#include "../impl/f32-vrndne.Bopt-rvv.c"
#endif
#define KERNEL test_rvv
#endif

#include "../spec/compare.c"

static void check_comparator_body(void) {
  static const uint32_t words[] = {0,0x80000000,0x7fc00001,0x7f800001,0xffc01234,0x7f800000,0xff800000,0x3fc00000,0xc0200000};
  for (unsigned i=0;i<sizeof(words)/sizeof(words[0]);++i) {
    for (unsigned j=0;j<sizeof(words)/sizeof(words[0]);++j) {
      float a, b;
      memcpy(&a, words+i, 4); memcpy(&b, words+j, 4);
      uint32_t am=words[i]&0x7fffffff, bm=words[j]&0x7fffffff;
      int expected=words[i]==words[j] || (am==0 && bm==0) || (am>0x7f800000 && bm>0x7f800000);
      assert(compare_outputs(&a, &b, 1)==expected);
    }
  }
}

static const uint32_t special[] = {
  0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x807fffff,
  0x00800000, 0x80800000, 0x3effffff, 0x3f000000, 0x3f000001,
  0xbeffffff, 0xbf000000, 0xbf000001, 0x3fc00000, 0xbfc00000,
  0x40200000, 0xc0200000, 0x4afffffd, 0x4afffffe, 0x4affffff,
  0x4b000000, 0x4b000001, 0xcafffffd, 0xcafffffe, 0xcaffffff,
  0xcb000000, 0xcb000001, 0x7f7fffff, 0xff7fffff,
  0x7f800000, 0xff800000, 0x7f800001, 0xff800001,
  0x7fc00000, 0xffc00000, 0x7fffffff, 0xffffffff
};
static const size_t lengths[] = {
  1,2,3,4,5,7,8,15,16,17,31,32,33,63,64,65,127,128,129,255,256,257
};

int main(void) {
#if defined(__aarch64__)
  uint64_t fpcr;
  __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
  assert(fpcr == 0);
#else
  unsigned frm;
  __asm__ volatile("csrr %0, frm" : "=r"(frm));
  assert(frm == 0);
#endif
  check_comparator_body();
  float input[264], output[264];
  uint32_t state = 0xabcddcba;
  for (unsigned k = 0; k < 64; ++k) {
    for (unsigned li = 0; li < sizeof(lengths)/sizeof(lengths[0]); ++li) {
      size_t n = lengths[li];
      for (size_t i = 0; i < n+3; ++i) {
        state ^= state << 13; state ^= state >> 17; state ^= state << 5;
        uint32_t u = k < 32 ? special[(i+k) % (sizeof(special)/sizeof(special[0]))] : state;
        memcpy(input+i, &u, sizeof(u));
      }
      KERNEL(n*sizeof(float), input, output, NULL);
      for (size_t i = 0; i < n; ++i) {
        uint32_t x, y;
        memcpy(&x, input+i, sizeof(x)); memcpy(&y, output+i, sizeof(y));
        printf("%u %zu %zu %08x %08x\n", k, n, i, x, y);
      }
    }
  }
  return 0;
}
