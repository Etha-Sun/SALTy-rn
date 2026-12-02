// Differential harness for f32-qs8-vcvt kernels (unmodified impl/). KERNEL = function name.
// cases mode : dt cases IN OUT      binary cases -> raw outputs (n+32 bytes per case, guard bytes 0x5A)
// exh mode   : dt exh SCALE_BITS ZP BLO BHI   per 2^20-float block: hash, model-mismatch count, first mismatch
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include "src/xnnpack/microparams.h"

void KERNEL(size_t batch, const float* input, int8_t* output, const struct xnn_f32_qs8_cvt_params* params);

static int8_t model(float x, float scale, int16_t zp) {
  volatile float y = x * scale;
  float yy = y;
  int32_t r;
  if (yy != yy) r = 0;
  else if (yy >= 2147483648.0f) r = INT32_MAX;
  else if (yy < -2147483648.0f) r = INT32_MIN;
  else r = (int32_t) nearbyintf(yy);
  int32_t s = r > 32767 ? 32767 : (r < -32768 ? -32768 : r);
  int32_t t = s + (int32_t) zp;
  t = t > 32767 ? 32767 : (t < -32768 ? -32768 : t);
  return (int8_t)(t > 127 ? 127 : (t < -128 ? -128 : t));
}
static float bits2f(uint32_t b) { float f; memcpy(&f, &b, 4); return f; }

#define BLK (1u << 20)
int main(int argc, char** argv) {
  if (argc >= 4 && !strcmp(argv[1], "cases")) {
    FILE* fi = fopen(argv[2], "rb");
    FILE* fo = fopen(argv[3], "wb");
    uint32_t nc;
    if (fread(&nc, 4, 1, fi) != 1) return 2;
    for (uint32_t c = 0; c < nc; c++) {
      uint32_t sb;
      int32_t zp;
      uint32_t n;
      if (fread(&sb, 4, 1, fi) != 1 || fread(&zp, 4, 1, fi) != 1 || fread(&n, 4, 1, fi) != 1) return 2;
      float* in = malloc((n + 16) * 4);
      int8_t* out = malloc(n + 32);
      if (fread(in, 4, n, fi) != n) return 2;
      for (int i = 0; i < 16; i++) in[n + i] = bits2f(0x7fc00000u);
      memset(out, 0x5A, n + 32);
      struct xnn_f32_qs8_cvt_params p;
      p.scalar.scale = bits2f(sb);
      p.scalar.output_zero_point = (int16_t) zp;
      KERNEL((size_t) n * 4, in, out, &p);
      fwrite(out, 1, n + 32, fo);
      free(in);
      free(out);
    }
    fclose(fo);
    return 0;
  }
  if (argc >= 6 && !strcmp(argv[1], "exh")) {
    uint32_t sb = (uint32_t) strtoul(argv[2], 0, 0);
    int zp = atoi(argv[3]);
    uint32_t blo = atoi(argv[4]), bhi = atoi(argv[5]);
    struct xnn_f32_qs8_cvt_params p;
    p.scalar.scale = bits2f(sb);
    p.scalar.output_zero_point = (int16_t) zp;
    float* in = malloc(BLK * 4 + 64);
    int8_t* out = malloc(BLK + 64);
    for (uint32_t b = blo; b < bhi; b++) {
      for (uint32_t i = 0; i < BLK; i++) in[i] = bits2f(b * BLK + i);
      memset(out, 0x5A, BLK + 64);
      KERNEL((size_t) BLK * 4, in, out, &p);
      uint64_t h = 1469598103934665603ull;
      uint32_t mism = 0, first = 0xffffffffu, mnan = 0;
      for (uint32_t i = 0; i < BLK; i++) {
        h = (h ^ (uint8_t) out[i]) * 1099511628211ull;
        if (out[i] != model(in[i], p.scalar.scale, p.scalar.output_zero_point)) {
          volatile float yv = in[i] * p.scalar.scale;
          float y2 = yv;
          if (y2 != y2) {
            mnan++;
          } else {
            if (!mism) first = i;
            mism++;
          }
        }
      }
      for (int i = 0; i < 64; i++) if ((uint8_t) out[BLK + i] != 0x5A) mism += 1u << 24;
      printf("%u %016llx %u %u %u\n", b, (unsigned long long) h, mnan, mism, first == 0xffffffffu ? 0 : b * BLK + first);
    }
    return 0;
  }
  return 1;
}
