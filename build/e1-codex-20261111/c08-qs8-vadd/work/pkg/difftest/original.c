/* Test driver: includes the unmodified frozen kernel and calls the real XNNPACK init. */
#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "src/xnnpack/common.h"
#include "src/xnnpack/microparams.h"
#include "src/xnnpack/microparams-init.h"
#if defined(TEST_NEON)
#include <arm_neon.h>
#define KERNEL test_neon
#if defined(TEST_LOWERED_NEON)
#include "qcp_neon_ptr_ops.h"
static void qcp_assert(int x) { assert(x); }
#include "unit.kernel.c"
#else
#include "qs8-vadd-minmax.A-neon.c"
#endif
#else
#define KERNEL test_rvv
#if defined(TEST_LOWERED_FIXED_RVV)
#include "qs8-vadd-minmax.Bopt_fixed-rvv.lowered.c"
#elif defined(TEST_FIXED_RVV)
#include "qs8-vadd-minmax.Bopt_fixed-rvv.c"
#elif defined(TEST_LOWERED_RVV)
#include "qs8-vadd-minmax.Bopt-rvv.lowered.c"
#else
#include "qs8-vadd-minmax.Bopt-rvv.c"
#endif
#endif

int main(void) {
  const int shifts[] = {13, 20, 24, 25, 26, 27, 28, 29, 30};
#if defined(TEST_EXTENDED_DOMAIN)
  const int zps[] = {-128, -127, -4, -1, 0, 1, 2, 4, 127};
#else
  const int zps[] = {0, 1, 2, 4, 127};
#endif
  const size_t lengths[] = {1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129};
  int8_t a[144], b[144], out[144];
  for (unsigned s = 0; s < sizeof(shifts)/sizeof(shifts[0]); s++)
  for (unsigned z = 0; z < sizeof(zps)/sizeof(zps[0]); z++)
  for (unsigned mode = 0; mode <
#if defined(TEST_EXTENDED_DOMAIN)
       4
#else
       3
#endif
       ; mode++)
  for (unsigned ni = 0; ni < sizeof(lengths)/sizeof(lengths[0]); ni++) {
    const int shift = shifts[s], ozp = zps[z];
    struct xnn_quantization_params aq = {.zero_point = 0, .scale = ldexpf(1.0f, 20-shift)};
    struct xnn_quantization_params bq = aq;
#if defined(TEST_EXTENDED_DOMAIN)
    aq.zero_point = mode == 0 ? 0 : mode == 1 ? -128 : 127;
    bq.zero_point = mode == 0 ? 0 : mode == 1 ? 127 : -128;
    if (mode == 2 && shift != 30) bq.scale *= 0.5f;
    if (mode == 3) aq.scale *= 0x1.fffffep0f;
#endif
    struct xnn_quantization_params oq = {.zero_point = ozp, .scale = 1.0f};
    struct xnn_qs8_add_minmax_params p;
    memset(&p, 0, sizeof(p));
    xnn_init_qs8_add_minmax_scalar_params(&p, &aq, &bq, &oq);
    assert(p.scalar.shift == shift);
#if defined(TEST_EXTENDED_DOMAIN)
    assert(p.scalar.a_multiplier == (mode == 3 ? 2097152 : 1048576));
    assert(p.scalar.b_multiplier == (mode == 2 && shift != 30 ? 524288 : 1048576));
    assert(p.scalar.bias == (1 << (shift-1)) - p.scalar.a_multiplier * aq.zero_point - p.scalar.b_multiplier * bq.zero_point);
#else
    assert(p.scalar.a_multiplier == 1048576);
    assert(p.scalar.b_multiplier == 1048576);
    assert(p.scalar.bias == (1 << (shift-1)));
#endif
    assert(p.scalar.output_zero_point == ozp);
    for (unsigned i = 0; i < sizeof(a); i++) {
      a[i] = mode == 0 ? 0 : (int8_t)(i*37u + mode*11u);
      b[i] = mode == 0 ? 0 : (int8_t)(i*73u + mode*29u);
    }
    memset(out, 0x5a, sizeof(out));
    KERNEL(lengths[ni], a, b, out, &p);
    /* Output suffix is ordinary allocated storage, no exceptional-memory experiment. */
    for (size_t i = lengths[ni]; i < sizeof(out); i++) assert(out[i] == 0x5a);
    printf("{\"shift\":%d,\"ozp\":%d,\"mode\":%u,\"n\":%zu,\"am\":%d,\"bm\":%d,\"bias\":%d,\"out\":[",
           shift, ozp, mode, lengths[ni], p.scalar.a_multiplier, p.scalar.b_multiplier, p.scalar.bias);
    for (size_t i = 0; i < lengths[ni]; i++) printf("%s%d", i ? "," : "", out[i]);
    puts("]}");
  }
  return 0;
}
