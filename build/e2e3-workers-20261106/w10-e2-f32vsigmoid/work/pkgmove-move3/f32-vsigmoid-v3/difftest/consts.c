// Prints the IEEE binary32 bit patterns of the hex-float literals used by the sigmoid kernels
// (same literals as in impl/f32-vsigmoid-avx-rr2-p5-div-u16.c and impl/f32-vsigmoid-rvv-rr2-p5-div-u2v.c).
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#define P(name, lit) do { float f = lit; uint32_t u; memcpy(&u, &f, 4); printf("%s %u\n", name, u); } while (0)
int main(void) {
  P("c_sign", -0.0f);
  P("c_magic", 0x1.8000FEp23f);
  P("c_log2e", 0x1.715476p0f);
  P("c_ln2_hi", -0x1.62E400p-1f);
  P("c_ln2_lo", -0x1.7F7D1Cp-20f);
  P("c_c5", 0x1.0F9F9Cp-7f);
  P("c_c4", 0x1.573A1Ap-5f);
  P("c_c3", 0x1.555A80p-3f);
  P("c_c2", 0x1.FFFDC6p-2f);
  P("c_c1", 0x1.FFFFF6p-1f);
  P("c_one", 1.0f);
  P("c_cutoff", -0x1.5D589Ep+6f);
  P("c_zero", 0.0f);
  return 0;
}
