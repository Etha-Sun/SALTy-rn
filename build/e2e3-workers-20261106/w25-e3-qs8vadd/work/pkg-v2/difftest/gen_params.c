/* Generates xnn_qs8_add_minmax_params records with the real xnn_init_qs8_add_minmax_scalar_params
 * (linked from XNNPACK src/microparams-init.c) or "wild" records (fields drawn directly, outside init's image).
 * usage: gen_params MODE SEED COUNT OUT   MODE = reach | wild
 * record layout = struct xnn_qs8_add_minmax_params (20 bytes, identical on x86-64 and aarch64). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include "src/xnnpack/microparams.h"
#include "src/xnnpack/microparams-init.h"

static uint64_t s;
static uint64_t rnd(void){ s ^= s<<13; s ^= s>>7; s ^= s<<17; return s; }
static int32_t rint8(void){ return (int32_t)(int8_t)(rnd()&255); }
static float mk(int e, int sign, int mode){ /* |x| = 2^e * (1+m) , m per mode */
  uint32_t m;
  switch (mode) { case 0: m = 0; break; case 1: m = 0x7fffff; break; case 2: m = 0x400000; break; case 3: m = 0x7fffff - (rnd()&7); break; default: m = (uint32_t)(rnd() & 0x7fffff); }
  uint32_t bits = ((uint32_t)(e+127) << 23) | m;
  float f; memcpy(&f, &bits, 4);
  return sign ? -f : f;
}
int main(int argc, char** argv){
  if (argc < 5) return 2;
  const char* mode = argv[1]; s = strtoull(argv[2],0,10)*0x9E3779B97F4A7C15ULL + 88172645463325252ULL;
  long n = atol(argv[3]); FILE* f = fopen(argv[4], "wb");
  struct xnn_qs8_add_minmax_params p;
  if (!strcmp(mode,"reach")) {
    for (long i=0;i<n;i++){
      int ea = -10 + (int)(rnd()%18), eb = -10 + (int)(rnd()%18);
      int sa = rnd()&1, sb = rnd()&1;
      /* ensure some extreme corners come up often */
      if ((rnd()&15)==0) ea = (rnd()&1)? -10 : 7;
      if ((rnd()&15)==0) eb = (rnd()&1)? -10 : 7;
      float ra = mk(ea, sa, (int)(rnd()%5)), rb = mk(eb, sb, (int)(rnd()%5));
      struct xnn_quantization_params qa, qb, qo;
      uint64_t pick = rnd()%8;
      qa.zero_point = pick==0 ? -128 : pick==1 ? 127 : pick==2 ? 0 : rint8();
      pick = rnd()%8;
      qb.zero_point = pick==0 ? -128 : pick==1 ? 127 : pick==2 ? 0 : rint8();
      pick = rnd()%8;
      qo.zero_point = pick==0 ? -128 : pick==1 ? 127 : pick==2 ? 0 : (pick==3 ? (int32_t)(int16_t)(rnd()&0xffff) : rint8());
      qa.scale = ra; qb.scale = rb; qo.scale = 1.0f;
      memset(&p, 0, sizeof p);
      xnn_init_qs8_add_minmax_scalar_params(&p, &qa, &qb, &qo);
      if (p.scalar.output_min != -128 || p.scalar.output_max != 127) return 3;
      fwrite(&p, sizeof p, 1, f);
    }
  } else {
    for (long i=0;i<n;i++){
      memset(&p, 0, sizeof p);
      p.scalar.a_zero_point = (int8_t)rnd(); p.scalar.b_zero_point = (int8_t)rnd();
      p.scalar.bias = (int32_t)rnd(); p.scalar.a_multiplier = (int32_t)rnd(); p.scalar.b_multiplier = (int32_t)rnd();
      p.scalar.shift = (int32_t)(rnd()%40);
      p.scalar.output_zero_point = (int16_t)rnd(); p.scalar.output_min = (int8_t)rnd(); p.scalar.output_max = (int8_t)rnd();
      fwrite(&p, sizeof p, 1, f);
    }
  }
  fclose(f); return 0;
}
