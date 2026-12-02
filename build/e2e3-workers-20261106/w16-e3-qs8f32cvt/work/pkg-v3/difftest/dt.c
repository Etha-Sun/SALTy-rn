/* Differential harness: runs one XNNPACK qs8-f32-vcvt kernel (selected by -DKERNEL_FILE and -DKERNEL_FN)
   on cases read from a binary file; prints output float bit patterns, one case per line.
   Case file: u32 ncases; per case: i32 zero_point, u32 scale_bits, u32 batch, batch input bytes padded to 4. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "src/xnnpack/microparams.h"
#include "src/xnnpack/vcvt.h"

#define XSTR(x) #x
#define STR(x) XSTR(x)
#include STR(KERNEL_FILE)

#define OUT_GUARD 16
#define IN_PAD 16

int main(int argc, char** argv) {
  FILE* f = fopen(argv[1], "rb");
  if (!f) { perror("open"); return 2; }
  uint32_t ncases;
  if (fread(&ncases, 4, 1, f) != 1) return 2;
  for (uint32_t c = 0; c < ncases; c++) {
    int32_t zp; uint32_t sbits, n;
    if (fread(&zp, 4, 1, f) != 1 || fread(&sbits, 4, 1, f) != 1 || fread(&n, 4, 1, f) != 1) return 2;
    size_t padded = (n + 3u) & ~3u;
    int8_t* in = (int8_t*) calloc(padded + IN_PAD, 1);
    if (fread(in, 1, padded, f) != padded) return 2;
    /* bytes after the batch are readable (XNN_OOB_READS) and deliberately hold a poison pattern */
    memset(in + n, 0x5a, padded + IN_PAD - n);
    uint32_t* out = (uint32_t*) malloc((n + 2 * OUT_GUARD) * 4);
    for (uint32_t i = 0; i < n + 2 * OUT_GUARD; i++) out[i] = 0xDEADBEEFu;
    struct xnn_qs8_f32_cvt_params params;
    memset(&params, 0, sizeof params);
    params.scalar.zero_point = zp;
    memcpy(&params.scalar.scale, &sbits, 4);
    KERNEL_FN(n, in, (float*) (out + OUT_GUARD), &params);
    int ok = 1;
    for (uint32_t i = 0; i < OUT_GUARD; i++) ok &= out[i] == 0xDEADBEEFu;
    for (uint32_t i = n + OUT_GUARD; i < n + 2 * OUT_GUARD; i++) ok &= out[i] == 0xDEADBEEFu;
    printf("%d", ok);
    for (uint32_t i = 0; i < n; i++) printf(" %08x", out[OUT_GUARD + i]);
    printf("\n");
    free(in); free(out);
  }
  return 0;
}
