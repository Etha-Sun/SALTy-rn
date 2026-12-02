#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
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

  const float vmagic_bias = 12583039.0f;
  const float vlog2e = 1.44269502162933349609375f;
  const float vminus_ln2_hi = -0.693145751953125f;
  const float vminus_ln2_lo = -1.428606765330187045037746429443359375e-6f;
  const float vc5 = 0.00828929059207439422607421875f;
  const float vc4 = 0.0418978221714496612548828125f;
  const float vc3 = 0.16667652130126953125f;
  const float vc2 = 0.4999915063381195068359375f;
  const float vc1 = 0.999999701976776123046875f;
  const float vone = 1.0f;
  const float vdenorm_cutoff = -87.33654022216796875f;

  batch >>= XNN_LOG2_SIZEOF_FLOAT;
  do {
    const size_t n = __riscv_vsetvl_e32m2(batch);
    vfloat32m2_t vx;
    qcp_p_vle32_v_f32m2(&vx, input, n);
    input += n;

    vuint32m2_t vz_bits;
    vuint32m2_t qcpv_t1;
    qcp_p_vreinterpret_v_f32m2_u32m2(&qcpv_t1, &vx);
    qcp_p_vor_vx_u32m2(&vz_bits, &qcpv_t1, UINT32_C(0x80000000), n);
    vfloat32m2_t vz;
    qcp_p_vreinterpret_v_u32m2_f32m2(&vz, &vz_bits);

    vfloat32m2_t vn;
    vfloat32m2_t qcpv_t2;
    qcp_p_vfmul_vf_f32m2(&qcpv_t2, &vz, vlog2e, n);
    qcp_p_vfadd_vf_f32m2(&vn, &qcpv_t2, vmagic_bias, n);

    vuint32m2_t vs_bits;
    vuint32m2_t qcpv_t3;
    qcp_p_vreinterpret_v_f32m2_u32m2(&qcpv_t3, &vn);
    qcp_p_vsll_vx_u32m2(&vs_bits, &qcpv_t3, 23, n);
    vfloat32m2_t vs;
    qcp_p_vreinterpret_v_u32m2_f32m2(&vs, &vs_bits);

    vfloat32m2_t qcpv_t4;
    qcp_p_vfsub_vf_f32m2(&qcpv_t4, &vn, vmagic_bias, n);
    qcp_p_copy_vfloat32m2_t(&vn, &qcpv_t4);

    vfloat32m2_t vt;
    vfloat32m2_t qcpv_t5;
    qcp_p_vfmul_vf_f32m2(&qcpv_t5, &vn, vminus_ln2_hi, n);
    qcp_p_vfadd_vv_f32m2(&vt, &qcpv_t5, &vz, n);
    vfloat32m2_t qcpv_t6;
    vfloat32m2_t qcpv_t7;
    qcp_p_vfmul_vf_f32m2(&qcpv_t7, &vn, vminus_ln2_lo, n);
    qcp_p_vfadd_vv_f32m2(&qcpv_t6, &qcpv_t7, &vt, n);
    qcp_p_copy_vfloat32m2_t(&vt, &qcpv_t6);

    vfloat32m2_t vp;
    vfloat32m2_t qcpv_t8;
    qcp_p_vfmul_vf_f32m2(&qcpv_t8, &vt, vc5, n);
    qcp_p_vfadd_vf_f32m2(&vp, &qcpv_t8, vc4, n);
    vfloat32m2_t qcpv_t9;
    qcp_p_vfmul_vv_f32m2(&qcpv_t9, &vp, &vt, n);
    qcp_p_vfadd_vf_f32m2(&vp, &qcpv_t9, vc3, n);
    vfloat32m2_t qcpv_t10;
    qcp_p_vfmul_vv_f32m2(&qcpv_t10, &vp, &vt, n);
    qcp_p_vfadd_vf_f32m2(&vp, &qcpv_t10, vc2, n);
    vfloat32m2_t qcpv_t11;
    qcp_p_vfmul_vv_f32m2(&qcpv_t11, &vp, &vt, n);
    qcp_p_vfadd_vf_f32m2(&vp, &qcpv_t11, vc1, n);

    vfloat32m2_t qcpv_t12;
    qcp_p_vfmul_vv_f32m2(&qcpv_t12, &vt, &vs, n);
    qcp_p_copy_vfloat32m2_t(&vt, &qcpv_t12);
    vfloat32m2_t ve;
    vfloat32m2_t qcpv_t13;
    qcp_p_vfmul_vv_f32m2(&qcpv_t13, &vt, &vp, n);
    qcp_p_vfadd_vv_f32m2(&ve, &qcpv_t13, &vs, n);

    vfloat32m2_t vd;
    qcp_p_vfadd_vf_f32m2(&vd, &ve, vone, n);
    vfloat32m2_t vf;
    qcp_p_vfdiv_vv_f32m2(&vf, &ve, &vd, n);

    vbool16_t vflush;
    qcp_p_vmflt_vf_f32m2_b16(&vflush, &vz, vdenorm_cutoff, n);
    vfloat32m2_t qcpv_t14;
    qcp_p_vfmerge_vfm_f32m2(&qcpv_t14, &vf, 0.0f, &vflush, n);
    qcp_p_copy_vfloat32m2_t(&vf, &qcpv_t14);

    vbool16_t vneg;
    vint32m2_t qcpv_t15;
    qcp_p_vreinterpret_v_f32m2_i32m2(&qcpv_t15, &vx);
    qcp_p_vmslt_vx_i32m2_b16(&vneg, &qcpv_t15, 0, n);
    vfloat32m2_t qcpv_t16;
    vfloat32m2_t qcpv_t17;
    qcp_p_vfrsub_vf_f32m2(&qcpv_t17, &vf, vone, n);
    qcp_p_vmerge_vvm_f32m2(&qcpv_t16, &qcpv_t17, &vf, &vneg, n);
    qcp_p_copy_vfloat32m2_t(&vf, &qcpv_t16);

    qcp_p_vse32_v_f32m2(output, &vf, n);
    output += n;

    batch -= n;
  } while (batch != 0);
}
