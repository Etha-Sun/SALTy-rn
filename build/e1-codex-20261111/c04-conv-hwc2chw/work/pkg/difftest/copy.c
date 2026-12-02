#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "qcp_neon_ptr_ops.h"

int main(void) {
  uint32_t rng = UINT32_C(0x004c04e1);
  uint64_t hash = UINT64_C(1469598103934665603);
  for (unsigned k=0;k<4096;k++) {
    uint32_t bits[4],out[4],again[4];
    for (unsigned j=0;j<4;j++) {
      rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
      bits[j]=rng;
    }
    float32x4_t src=vreinterpretq_f32_u32(vld1q_u32(bits));
    float32x4_t dst=vmovq_n_f32(0.0f);
    qcp_copy_float32x4_t(&dst,&src);
    vst1q_u32(out,vreinterpretq_u32_f32(dst));
    vst1q_u32(again,vreinterpretq_u32_f32(src));
    if (memcmp(bits,out,sizeof bits) || memcmp(bits,again,sizeof bits)) return 1;
    for (unsigned j=0;j<4;j++) hash=(hash ^ out[j])*UINT64_C(1099511628211);
  }
  printf("COPY_OK 4096 %016" PRIx64 "\n",hash);
  return 0;
}
