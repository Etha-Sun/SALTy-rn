// Copyright 2026 Google LLC
//
// This source code is licensed under the BSD-style license found in the
// LICENSE file in the root directory of this source tree.

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include <riscv_vector.h>

#include "src/xnnpack/common.h"
#include "src/xnnpack/microparams.h"
#include "src/xnnpack/vunary.h"


void xnn_f32_vsigmoid_ukernel__rvv_rr2_p5_div_u2v(
    size_t batch,
    const float* input,
    float* output,
    const struct xnn_f32_default_params* restrict params)
{
  assert(batch != 0);
  assert(batch % sizeof(float) == 0);
  assert(input != NULL);
  assert(output != NULL);

  const float vmagic_bias = 0x1.8000FEp23f;
  const float vlog2e = 0x1.715476p0f;
  const float vminus_ln2_hi = -0x1.62E400p-1f;
  const float vminus_ln2_lo = -0x1.7F7D1Cp-20f;
  const float vc5 = 0x1.0F9F9Cp-7f;
  const float vc4 = 0x1.573A1Ap-5f;
  const float vc3 = 0x1.555A80p-3f;
  const float vc2 = 0x1.FFFDC6p-2f;
  const float vc1 = 0x1.FFFFF6p-1f;
  const float vone = 1.0f;
  const float vdenorm_cutoff = -0x1.5D589Ep+6f;

  batch >>= XNN_LOG2_SIZEOF_FLOAT;
  do {
    const size_t n = __riscv_vsetvl_e32m2(batch);
    const vfloat32m2_t vx = __riscv_vle32_v_f32m2(input, n);
    input += n;

    const vuint32m2_t vz_bits = __riscv_vor_vx_u32m2(__riscv_vreinterpret_v_f32m2_u32m2(vx), UINT32_C(0x80000000), n);
    const vfloat32m2_t vz = __riscv_vreinterpret_v_u32m2_f32m2(vz_bits);

    vfloat32m2_t vn = __riscv_vfadd_vf_f32m2(__riscv_vfmul_vf_f32m2(vz, vlog2e, n), vmagic_bias, n);

    const vuint32m2_t vs_bits = __riscv_vsll_vx_u32m2(__riscv_vreinterpret_v_f32m2_u32m2(vn), 23, n);
    const vfloat32m2_t vs = __riscv_vreinterpret_v_u32m2_f32m2(vs_bits);

    vn = __riscv_vfsub_vf_f32m2(vn, vmagic_bias, n);

    vfloat32m2_t vt = __riscv_vfadd_vv_f32m2(__riscv_vfmul_vf_f32m2(vn, vminus_ln2_hi, n), vz, n);
    vt = __riscv_vfadd_vv_f32m2(__riscv_vfmul_vf_f32m2(vn, vminus_ln2_lo, n), vt, n);

    vfloat32m2_t vp = __riscv_vfadd_vf_f32m2(__riscv_vfmul_vf_f32m2(vt, vc5, n), vc4, n);
    vp = __riscv_vfadd_vf_f32m2(__riscv_vfmul_vv_f32m2(vp, vt, n), vc3, n);
    vp = __riscv_vfadd_vf_f32m2(__riscv_vfmul_vv_f32m2(vp, vt, n), vc2, n);
    vp = __riscv_vfadd_vf_f32m2(__riscv_vfmul_vv_f32m2(vp, vt, n), vc1, n);

    vt = __riscv_vfmul_vv_f32m2(vt, vs, n);
    const vfloat32m2_t ve = __riscv_vfadd_vv_f32m2(__riscv_vfmul_vv_f32m2(vt, vp, n), vs, n);

    const vfloat32m2_t vd = __riscv_vfadd_vf_f32m2(ve, vone, n);
    vfloat32m2_t vf = __riscv_vfdiv_vv_f32m2(ve, vd, n);

    const vbool16_t vflush = __riscv_vmflt_vf_f32m2_b16(vz, vdenorm_cutoff, n);
    vf = __riscv_vfmerge_vfm_f32m2(vf, 0.0f, vflush, n);

    const vbool16_t vneg = __riscv_vmslt_vx_i32m2_b16(__riscv_vreinterpret_v_f32m2_i32m2(vx), 0, n);
    vf = __riscv_vmerge_vvm_f32m2(__riscv_vfrsub_vf_f32m2(vf, vone, n), vf, vneg, n);

    __riscv_vse32_v_f32m2(output, vf, n);
    output += n;

    batch -= n;
  } while (batch != 0);
}
