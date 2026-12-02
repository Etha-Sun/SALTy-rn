// Differential-test harness for f32-ibilinear kernels (all share one signature).
// Build with -DKERNEL=<symbol>.  Prints one line per case: canonical-NaN output hash, raw hash.
// Platform independent: all data are derived from integer RNG + bit casts.
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void KERNEL(size_t output_pixels, size_t channels, const float** input, size_t input_offset,
            const float* weights, float* output, size_t output_increment);

static uint64_t rs;
static uint64_t rnd(void) {
  rs ^= rs >> 12; rs ^= rs << 25; rs ^= rs >> 27;
  return rs * 0x2545F4914F6CDD1DULL;
}
static float bitsf(uint32_t b) { float f; memcpy(&f, &b, 4); return f; }
static uint32_t fbits(float f) { uint32_t b; memcpy(&b, &f, 4); return b; }

// mode 0: uniform finite in [-4,4]-ish; 1: wide-range random bits (finite or not); 2: special-value mix;
// 3: denormal / tiny; 4: huge (overflow-prone)
static float gen(int mode) {
  uint64_t r = rnd();
  switch (mode) {
    case 0: return (float)((int32_t)(r >> 40) - (1 << 23)) / (float)(1 << 21);
    case 1: return bitsf((uint32_t)(r >> 32));
    case 2: {
      static const uint32_t sp[] = {0x00000000, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000,
                                    0x7fc00000, 0xffc00000, 0x7fa00001, 0x00000001, 0x80000001, 0x007fffff,
                                    0x00800000, 0x7f7fffff, 0xff7fffff, 0x3f000000, 0x34000000};
      if ((r >> 60) < 9) return bitsf(sp[(r >> 8) % (sizeof(sp) / sizeof(sp[0]))]);
      return (float)((int32_t)(r >> 40) - (1 << 23)) / (float)(1 << 21);
    }
    case 3: return bitsf((uint32_t)(r >> 32) & 0x807fffffu);
    default: return bitsf(((uint32_t)(r >> 32) & 0x807fffffu) | 0x7e800000u);
  }
}

static uint64_t fnv(uint64_t h, uint32_t v) {
  for (int i = 0; i < 4; i++) { h ^= (v >> (8 * i)) & 0xff; h *= 0x100000001b3ULL; }
  return h;
}

#define PAD 16
int main(int argc, char** argv) {
  int bad = 0;
  uint64_t seed0 = argc > 1 ? strtoull(argv[1], 0, 0) : 1;
  int ncases = argc > 2 ? atoi(argv[2]) : 400;
  static const size_t chan_list[] = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,23,24,25,31,32,33,
                                     47,48,49,63,64,65,66,95,96,97,127,128,129,130,191,192,193,255,256,257,
                                     300,511,512,513,1000};
  const int nch = sizeof(chan_list) / sizeof(chan_list[0]);
  for (int cs = 0; cs < ncases; cs++) {
    rs = seed0 * 0x9E3779B97F4A7C15ULL + (uint64_t)cs * 0xD1B54A32D192ED03ULL + 12345;
    for (int k = 0; k < 4; k++) rnd();
    size_t channels_f = chan_list[cs % nch];
    if (cs >= nch * 3) channels_f = 1 + rnd() % 700;
    size_t pixels = 1 + rnd() % 5;
    int vmode = (int)(rnd() % 5);
    int wmode = (int)(rnd() % 5);
    size_t offset_f = rnd() % 5;           // input_offset in floats (0..4), turned into bytes
    size_t out_inc_f = rnd() % 4;          // output_increment in floats
    size_t rows = 1 + rnd() % 6;
    size_t row_f = channels_f + (rnd() % 7);        // row pitch in floats
    size_t in_f = rows * row_f + offset_f + channels_f + PAD + 8;
    float* in = (float*)malloc(in_f * 4);
    for (size_t i = 0; i < in_f; i++) in[i] = gen(vmode);
    // some cases: make the four rows of a pixel overlap or alias exactly
    const float** ind = (const float**)malloc(pixels * 4 * sizeof(float*));
    for (size_t p = 0; p < pixels; p++) {
      int alias = (int)(rnd() % 4);
      size_t r0 = rnd() % rows;
      for (int k = 0; k < 4; k++) {
        size_t r = (alias == 0) ? r0 : rnd() % rows;
        size_t shift = (alias == 3) ? rnd() % (channels_f / 2 + 1) : 0;   // overlapping windows
        // pointer + input_offset must stay inside buffer: reserve offset_f at the front by using in + (r*row_f)
        ind[p * 4 + k] = in + r * row_f + shift;
        // adjust so that pointer + offset + channels (+pad) fits
        if (r * row_f + shift + offset_f + channels_f + PAD > in_f) ind[p * 4 + k] = in;
      }
    }
    float* w = (float*)malloc(pixels * 2 * sizeof(float));
    for (size_t i = 0; i < pixels * 2; i++) w[i] = gen(wmode);
    size_t out_f = pixels * (channels_f + out_inc_f) + 2 * PAD;
    float* out = (float*)malloc(out_f * 4);
    for (size_t i = 0; i < out_f; i++) out[i] = bitsf(0xdeadbee0u + (uint32_t)(i & 15));
    float* outp = out + PAD;
    KERNEL(pixels, channels_f * 4, ind, offset_f * 4, w, outp, out_inc_f * 4);
    uint64_t hc = 0xcbf29ce484222325ULL, hr = hc;
    for (size_t i = 0; i < out_f; i++) {
      uint32_t b = fbits(out[i]);
      uint32_t c = ((b & 0x7fffffffu) > 0x7f800000u) ? 0x7fc00000u : b;
      int inside = 0;
      if (i >= PAD) {
        size_t j = i - PAD;
        size_t px = j / (channels_f + out_inc_f), rem = j % (channels_f + out_inc_f);
        inside = (px < pixels && rem < channels_f);
      }
      if (!inside) { c = b; }   // guard / gap cells must be untouched (compared exactly)
      hc = fnv(hc, c);
      hr = fnv(hr, b);
    }
    printf("case %d ch=%zu px=%zu vm=%d wm=%d off=%zu inc=%zu canon=%016llx raw=%016llx\n", cs, channels_f, pixels,
           vmode, wmode, offset_f, out_inc_f, (unsigned long long)hc, (unsigned long long)hr);
    free(in); free(ind); free(w); free(out);
  }
  return bad;
}
