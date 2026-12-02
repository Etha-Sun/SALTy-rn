/* Execute the frozen implementation through its original entry point. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <assert.h>
#include "src/xnnpack/common.h"
#include "src/xnnpack/math.h"
#include "src/xnnpack/microparams.h"
#if defined(NEON)
#include <arm_neon.h>
#include "../impl/f32-dwconv2d-chw.A-neon.c"
#define kernel test_neon
#else
#if defined(LOWERED_RVV_SOURCE)
#include LOWERED_RVV_SOURCE
#else
#include "../impl/f32-dwconv2d-chw.Bopt-rvv.c"
#endif
#define kernel test_rvv
#endif

int main(void) {
  unsigned long control;
#if defined(NEON)
  __asm__ volatile("mrs %0, fpcr" : "=r"(control));
#else
  __asm__ volatile("csrr %0, frm" : "=r"(control));
#endif
  if (control != 0) return 2;
  /* Full arrays provide readable storage for the original vector windows.
     H=1, W=3, all unused storage and the zero row contain +0. */
  float input[128] = {1.0f, -16777216.0f, 0.0f};
  float zero[128] = {0};
  float weights[10] = {16777216.0f, 0, 0, 0, 1.0f, 1.0f, 0, 0, 0, 0};
  float output[3] = {0};
  struct xnn_f32_minmax_params params;
  params.scalar.min = -1073741824.0f;
  params.scalar.max = 1073741824.0f;
  kernel(1, 3 * sizeof(float), input, weights, zero, output, 1, &params);
  uint32_t bits[3];
  memcpy(bits, output, sizeof(bits));
  printf("finite-order %08x %08x %08x\n", bits[0], bits[1], bits[2]);
  /* Nonempty positive witness, then a known NaN-clamp family difference. */
  memset(input, 0, sizeof(input));
  memset(weights, 0, sizeof(weights));
  kernel(1, sizeof(float), input, weights, zero, output, 1, &params);
  memcpy(bits, output, sizeof(float));
  printf("zero-witness %08x\n", bits[0]);
  uint32_t qnan = 0x7fc12345u;
  memcpy(input, &qnan, sizeof(qnan));
  weights[5] = 1.0f;
  kernel(1, sizeof(float), input, weights, zero, output, 1, &params);
  memcpy(bits, output, sizeof(float));
  printf("nan-clamp %08x\n", bits[0]);
  return 0;
}
