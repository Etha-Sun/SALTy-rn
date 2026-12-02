/* C-level driver for the ORIGINAL kernels (impl/f32-rmax-*.c, compiled unmodified, -DKERNEL=<ukernel name>).
   stdin, one case per line (hex 32-bit float bit patterns): n init x0 .. x(n-1)
   stdout, one line per case: result bits (hex) of  KERNEL(n * 4, x, &out, &params)  with out initialised to init.
   Guard floats after the input are zero; the kernels are XNN_OOB_READS so only the n inputs are semantically read. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "src/xnnpack/microparams.h"

void KERNEL(size_t batch, const float* input, float* output, const struct xnn_f32_default_params* params);

int main(void) {
  unsigned n;
  unsigned init;
  struct xnn_f32_default_params params;
  memset(&params, 0, sizeof params);
  while (scanf("%x %x", &n, &init) == 2) {
    uint32_t* buf = calloc(n + 64, 4);
    for (unsigned i = 0; i < n; i++) {
      unsigned v;
      if (scanf("%x", &v) != 1) return 3;
      buf[i] = v;
    }
    uint32_t out = init;
    KERNEL((size_t)n * 4, (const float*)buf, (float*)&out, &params);
    printf("%08x\n", (unsigned)out);
    free(buf);
  }
  return 0;
}
