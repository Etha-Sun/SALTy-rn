/* Execute original XNNPACK scalar bodies and rule-generated copy bodies. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include "src/xnnpack/common.h"
#include "src/xnnpack/math.h"
#ifdef TEST_RVV
#include "qcp_rvv_ptr_ops.h"
#else
#include "qcp_neon_ptr_ops.h"
#endif
static uint32_t state = UINT32_C(0x004c0438);
static uint64_t digest = UINT64_C(1469598103934665603);
static uint32_t next(void) {
  state ^= state << 13; state ^= state >> 17; state ^= state << 5;
  return state;
}
static void record(uint64_t v) { digest = (digest ^ v) * UINT64_C(1099511628211); }
int main(void) {
  for (unsigned k = 0; k < 4096; k++) {
    size_t a = ((uint64_t)next() << 32) | next();
    size_t b = ((uint64_t)next() << 32) | next();
    size_t d = doz(a, b);
    size_t r = round_down_po2(a, 4);
    if ((__uint128_t)d + (a > b ? b : 0) != (a > b ? a : 0)) return 1;
    if (r > a || a - r >= 4 || r % 4 != 0) return 2;
    record(d); record(r);
  }
#ifdef TEST_RVV
  size_t maxvl = __riscv_vsetvlmax_e32m1();
  if (maxvl > 16) return 3;
  for (size_t vl = 1; vl <= maxvl; vl++) {
    for (unsigned k = 0; k < 256; k++) {
      uint32_t bits[16], ints[16], floats[16];
      for (size_t j = 0; j < vl; j++) bits[j] = next();
      vint32m1_t isrc = __riscv_vle32_v_i32m1((const int32_t *)bits, vl);
      vint32m1_t idst = __riscv_vmv_v_x_i32m1(0, vl);
      vfloat32m1_t fsrc = __riscv_vreinterpret_v_i32m1_f32m1(isrc);
      vfloat32m1_t fdst = __riscv_vfmv_v_f_f32m1(0.0f, vl);
      qcp_p_copy_vint32m1_t(&idst, &isrc);
      qcp_p_copy_vfloat32m1_t(&fdst, &fsrc);
      __riscv_vse32_v_i32m1((int32_t *)ints, idst, vl);
      __riscv_vse32_v_u32m1(floats, __riscv_vreinterpret_v_f32m1_u32m1(fdst), vl);
      for (size_t j = 0; j < vl; j++) {
        if (ints[j] != bits[j] || floats[j] != bits[j]) return 4;
        record(ints[j]); record(floats[j]);
      }
    }
  }
#else
  for (unsigned k = 0; k < 4096; k++) {
    uint32_t bits[4], got[4];
    for (unsigned j = 0; j < 4; j++) bits[j] = next();
    float32x4_t src = vreinterpretq_f32_u32(vld1q_u32(bits));
    float32x4_t dst = vmovq_n_f32(0.0f);
    qcp_copy_float32x4_t(&dst, &src);
    vst1q_u32(got, vreinterpretq_u32_f32(dst));
    for (unsigned j = 0; j < 4; j++) {
      if (got[j] != bits[j]) return 5;
      record(got[j]);
    }
  }
#endif
  printf("HELPERS_OK %016llx\n", (unsigned long long)digest);
  return 0;
}
