/* C-level driver for the ORIGINAL qs8-f32-vcvt kernels (impl/.../qs8-f32-vcvt-{neon-u32,avx2-u16}.c, compiled unmodified,
   -DKERNEL=<ukernel name>).
   stdin, one case per line (hex unless noted): n zero_point(signed decimal) scale_bits x0 .. x(n-1)   (x_i: int8 as two's complement byte)
   stdout, one line per case: the n output float bit patterns (hex) of  KERNEL(n, input, output, &params).
   The input buffer is followed by zero guard bytes (the kernels are XNN_OOB_READS: they may read up to 7 bytes past input[n)). */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "src/xnnpack/microparams.h"

void KERNEL(size_t batch, const int8_t* input, float* output, const struct xnn_qs8_f32_cvt_params* params);

int main(void) {
  unsigned n;
  int zp;
  unsigned scale_bits;
  while (scanf("%x %d %x", &n, &zp, &scale_bits) == 3) {
    int8_t* in = calloc(n + 64, 1);
    uint32_t* out = calloc(n + 16, 4);
    for (unsigned i = 0; i < n; i++) {
      unsigned v;
      if (scanf("%x", &v) != 1) return 3;
      in[i] = (int8_t)v;
    }
    struct xnn_qs8_f32_cvt_params params;
    memset(&params, 0, sizeof params);
    params.scalar.zero_point = zp;
    memcpy(&params.scalar.scale, &scale_bits, 4);
    KERNEL((size_t)n, in, (float*)out, &params);
    for (unsigned i = 0; i < n; i++) printf("%08x%c", (unsigned)out[i], i + 1 == n ? '\n' : ' ');
    free(in);
    free(out);
  }
  return 0;
}
