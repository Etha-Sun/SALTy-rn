// Copyright 2026 The Vekto project
//
// RISC-V Vector (RVV) port of src/qu8-vprelu/gen/qu8-vprelu-avx2-u16.c.
// Same arithmetic as the AVX2 kernel (int32 PReLU, fp32 rescale, clamp,
// magic-bias rounding, saturating narrow to uint8); vector-length agnostic.

#include <assert.h>

#include <riscv_vector.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/vbinary.h"


void xnn_qu8_vprelu_ukernel__rvv_u1v(
    size_t batch,
    const uint8_t* input_a,
    const uint8_t* input_b,
    uint8_t* output,
    const union xnn_qs8_vprelu_scalar_params* restrict params)
{
  assert(batch != 0);
  assert(batch % sizeof(uint8_t) == 0);
  assert(input_a != NULL);
  assert(input_b != NULL);
  assert(output != NULL);

  const int32_t input_zero_point = params->scalar.input_zero_point;
  const int32_t slope_zero_point = params->scalar.slope_zero_point;
  const float positive_multiplier = params->scalar.positive_multiplier;
  const float negative_multiplier = params->scalar.negative_multiplier;
  const float output_min_less_zero_point = (int32_t) params->scalar.output_min - (int32_t) params->scalar.output_zero_point;
  const float output_max_less_zero_point = (int32_t) params->scalar.output_max - (int32_t) params->scalar.output_zero_point;
  const float magic_bias = 12582912.0f;
  const int32_t magic_bias_less_output_zero_point = INT32_C(0x4B400000) - (int32_t) params->scalar.output_zero_point;

  do {
    const size_t n = __riscv_vsetvl_e8m1(batch);

    vuint8m1_t va_u8v = __riscv_vle8_v_u8m1(input_a, n); input_a += n;
    vint32m4_t va_i32v = __riscv_vreinterpret_v_u32m4_i32m4(__riscv_vzext_vf4_u32m4(va_u8v, n));
    vuint8m1_t vb_u8v = __riscv_vle8_v_u8m1(input_b, n); input_b += n;
    vint32m4_t vb_i32v = __riscv_vreinterpret_v_u32m4_i32m4(__riscv_vzext_vf4_u32m4(vb_u8v, n));

    vint32m4_t va_sub = __riscv_vsub_vx_i32m4(va_i32v, input_zero_point, n);
    vint32m4_t vb_sub = __riscv_vsub_vx_i32m4(vb_i32v, slope_zero_point, n);
    vbool8_t vcompare = __riscv_vmslt_vx_i32m4_b8(va_sub, 0, n);
    vint32m4_t vprod = __riscv_vmul_vv_i32m4(va_sub, vb_sub, n);
    vint32m4_t vacc = __riscv_vmerge_vvm_i32m4(va_sub, vprod, vcompare, n);

    vfloat32m4_t vscale = __riscv_vfmv_v_f_f32m4(positive_multiplier, n);
    vscale = __riscv_vfmerge_vfm_f32m4(vscale, negative_multiplier, vcompare, n);

    vfloat32m4_t vfpacc = __riscv_vfcvt_f_x_v_f32m4(vacc, n);
    vfpacc = __riscv_vfmul_vv_f32m4(vfpacc, vscale, n);

    vfpacc = __riscv_vfmax_vf_f32m4(vfpacc, output_min_less_zero_point, n);
    vfpacc = __riscv_vfmin_vf_f32m4(vfpacc, output_max_less_zero_point, n);
    vfpacc = __riscv_vfadd_vf_f32m4(vfpacc, magic_bias, n);
    vint32m4_t vout_i32v = __riscv_vreinterpret_v_f32m4_i32m4(vfpacc);
    vout_i32v = __riscv_vsub_vx_i32m4(vout_i32v, magic_bias_less_output_zero_point, n);

    // Saturating narrow int32 -> int16 -> uint8 (same as _mm_packs_epi32 followed by _mm_packus_epi16).
    vint16m2_t vout_i16v = __riscv_vnclip_wx_i16m2(vout_i32v, 0, __RISCV_VXRM_RNU, n);
    vout_i16v = __riscv_vmax_vx_i16m2(vout_i16v, 0, n);
    vuint16m2_t vout_u16v = __riscv_vreinterpret_v_i16m2_u16m2(vout_i16v);
    vuint8m1_t vout_u8v = __riscv_vnclipu_wx_u8m1(vout_u16v, 0, __RISCV_VXRM_RNU, n);
    __riscv_vse8_v_u8m1(output, vout_u8v, n); output += n;

    batch -= n;
  } while (batch != 0);
}
