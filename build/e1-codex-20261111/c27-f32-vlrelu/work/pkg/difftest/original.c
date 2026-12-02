#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <assert.h>
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
#define qcp_assert(x) assert(x)
struct xnn_f32_lrelu_params { struct { float slope; } scalar; };
#ifdef NEON
#include <arm_neon.h>
#ifdef LOWERED
#include "qcp_neon_ptr_ops.h"
#include "neon-body.c"
#else
#include "../impl/f32-vlrelu.A-neon.c"
#endif
#define KERNEL test_neon
#else
#ifdef LOWERED
#include "rvv-body.c"
#else
#include "../impl/f32-vlrelu.Bopt-rvv.c"
#endif
#define KERNEL test_rvv
#endif
static const uint32_t pool[] = {
  0, 0x80000000, 0x3f800000, 0xbf800000, 0x3e800000, 0xbe800000,
  1, 0x80000001, 0x007fffff, 0x807fffff, 0x00800000, 0x80800000,
  0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
  0x7fc12345, 0xffc12345, 0x7f812345, 0xff812345
};
int main(void) {
#ifdef WITNESS
  float input[4], output[1];
  uint32_t bits = 0xffc12345;
  for (unsigned i=0; i<4; ++i) memcpy(&input[i], &bits, 4);
  struct xnn_f32_lrelu_params params;
  params.scalar.slope = 0.25f;
  KERNEL(sizeof(float), input, output, &params);
  memcpy(&bits, &output[0], 4);
  printf("%08x\n", bits);
  return 0;
#else
  float input[1032], output[1032];
  struct xnn_f32_lrelu_params params;
  uint32_t seed = 0x1234abcd;
  for (unsigned s = 0; s < sizeof(pool)/sizeof(pool[0]); ++s) {
    memcpy(&params.scalar.slope, &pool[s], 4);
    for (unsigned n = 1; n <= 1025; ++n) {
      for (unsigned i = 0; i < n + 4; ++i) {
        seed = seed * 1664525u + 1013904223u;
        uint32_t u = i < 40 ? pool[(i+n)%20] : seed;
        memcpy(&input[i], &u, 4);
      }
      for (unsigned i = 0; i < 1032; ++i) {
        uint32_t u = 0x4badcafe;
        memcpy(&output[i], &u, 4);
      }
      KERNEL(n * sizeof(float), input, output, &params);
      if (fwrite(output, 4, n+1, stdout) != n+1) return 2;
    }
  }
  return 0;
#endif
}
