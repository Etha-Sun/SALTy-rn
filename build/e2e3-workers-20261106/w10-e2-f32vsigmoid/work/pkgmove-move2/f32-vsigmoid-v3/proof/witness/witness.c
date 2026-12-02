/* Non-emptiness witness of spec.c::equivalent at the C level: one concrete call satisfying its precondition
 * (batch = 84 bytes = 21 floats, non-zero and a multiple of 4; input with 21 readable floats; two further
 * disjoint 21-float output buffers; no NaN input).  21 = 16 + 5 lanes: the AVX main loop and the masked tail both run.
 * Compiled once per kernel (-DKERNEL=...), run natively (AVX) / under qemu (RVV, VLEN 128/256/512);
 * prints the 21 output bit patterns.  proof/check.py compares them with each other and with the Coq witness
 * (proof/bridge/Lanes/WitnessList.v). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct xnn_f32_default_params { char unused; };
void KERNEL(size_t batch, const float* input, float* output, const struct xnn_f32_default_params* params);

static const uint32_t W[21] = {
  0x3F800000u, 0xBF800000u, 0x00000000u, 0x80000000u, 0x41A00000u, 0xC1A00000u, 0x42C80000u,
  0xC2C80000u, 0x3F000000u, 0xBF000000u, 0x40490FDBu, 0x3DCCCCCDu, 0xBDCCCCCDu, 0x40000000u,
  0x40400000u, 0xC0400000u, 0x41200000u, 0xC1200000u, 0x3E800000u, 0x3FC00000u, 0xBFC00000u};

int main(void) {
  float* in = malloc(21 * sizeof(float));
  float* out = malloc(21 * sizeof(float));
  memcpy(in, W, sizeof W);
  memset(out, 0, 21 * sizeof(float));
  struct xnn_f32_default_params p = {0};
  KERNEL(21 * sizeof(float), in, out, &p);
  for (int i = 0; i < 21; i++) {
    uint32_t b;
    memcpy(&b, &out[i], 4);
    printf("%u\n", (unsigned) b);
  }
  return 0;
}
