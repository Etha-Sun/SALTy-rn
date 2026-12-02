#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
#include <riscv_vector.h>
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
#include <assert.h>

void test_rvv(
    size_t batch,
    const int8_t* restrict input_a,
    const int8_t* restrict input_b,
    int8_t* restrict output,
    const union xnn_qs8_mul_minmax_params* restrict params)
{
  assert(batch != 0);
  assert(batch % sizeof(int8_t) == 0);
  assert(input_a != NULL);
  assert(input_b != NULL);
  assert(output != NULL);

  const int8_t a_zp = params->scalar.a_zero_point;
  const int8_t b_zp = params->scalar.b_zero_point;
  const float scale = params->scalar.scale;
  const float out_zp = (float)params->scalar.output_zero_point;
  const int8_t out_min = params->scalar.output_min;
  const int8_t out_max = params->scalar.output_max;

  // Strategy: Identify if clamping instructions can be bypassed
  const bool skip_min = (out_min == -128);
  const bool skip_max = (out_max == 127);

  const size_t vlmax = __riscv_vsetvlmax_e8m2();
  
  // Hoist the scalar-to-vector splat. Splats use IntPipe, allowing overlap with FMAs later.
  vfloat32m8_t vout_zp_vec;
  qcp_p_vfmv_v_f_f32m8(&vout_zp_vec, out_zp, vlmax);

  // Main Loop: Unrolled by 2 with Sequencer Balancing
  for (; batch >= 2 * vlmax; batch -= 2 * vlmax) {
    // Stage 1: Load data for both blocks (VLS Sequencer)
    vint8m2_t va1;
    qcp_p_vle8_v_i8m2(&va1, input_a, vlmax);
    vint8m2_t vb1;
    qcp_p_vle8_v_i8m2(&vb1, input_b, vlmax);
    vint8m2_t va2;
    qcp_p_vle8_v_i8m2(&va2, input_a + vlmax, vlmax);
    vint8m2_t vb2;
    qcp_p_vle8_v_i8m2(&vb2, input_b + vlmax, vlmax);

    // Stage 2: Integer widening compute for Block 1 (VXS-Int Sequencer)
    vint16m4_t vxa1;
    qcp_p_vwsub_vx_i16m4(&vxa1, &va1, a_zp, vlmax);
    vint16m4_t vxb1;
    qcp_p_vwsub_vx_i16m4(&vxb1, &vb1, b_zp, vlmax);
    vint32m8_t vacc1;
    qcp_p_vwmul_vv_i32m8(&vacc1, &vxa1, &vxb1, vlmax);

    // Stage 3: FP compute for Block 1 (VXS-FP) interleaved with Block 2 Int (VXS-Int)
    vfloat32m8_t vfpacc1;
    qcp_p_vfcvt_f_x_v_f32m8(&vfpacc1, &vacc1, vlmax);
    vint16m4_t vxa2;
    qcp_p_vwsub_vx_i16m4(&vxa2, &va2, a_zp, vlmax); // Overlap FP convert
    
    vfloat32m8_t vout_fp1;
    qcp_p_vfmadd_vf_f32m8(&vout_fp1, &vfpacc1, scale, &vout_zp_vec, vlmax);
    vint16m4_t vxb2;
    qcp_p_vwsub_vx_i16m4(&vxb2, &vb2, b_zp, vlmax); // Overlap FMA
    
    vint16m4_t vout16_1;
    qcp_p_vfncvt_x_f_w_i16m4(&vout16_1, &vout_fp1, vlmax);
    vint32m8_t vacc2;
    qcp_p_vwmul_vv_i32m8(&vacc2, &vxa2, &vxb2, vlmax); // Overlap narrowing

    // Stage 4: Finalize Block 1 and start Block 2 FP
    vint8m2_t vout1;
    qcp_p_vnclip_wx_i8m2(&vout1, &vout16_1, 0, __RISCV_VXRM_RDN, vlmax);
    vfloat32m8_t vfpacc2;
    qcp_p_vfcvt_f_x_v_f32m8(&vfpacc2, &vacc2, vlmax); // Overlap saturation

    if (!skip_min) { vint8m2_t qcpv_t1; qcp_p_vmax_vx_i8m2(&qcpv_t1, &vout1, out_min, vlmax); qcp_p_copy_vint8m2_t(&vout1, &qcpv_t1); }
    if (!skip_max) { vint8m2_t qcpv_t2; qcp_p_vmin_vx_i8m2(&qcpv_t2, &vout1, out_max, vlmax); qcp_p_copy_vint8m2_t(&vout1, &qcpv_t2); }
    qcp_p_vse8_v_i8m2(output, &vout1, vlmax); // Dispatch store (VSS)

    // Stage 5: Finalize Block 2
    vfloat32m8_t vout_fp2;
    qcp_p_vfmadd_vf_f32m8(&vout_fp2, &vfpacc2, scale, &vout_zp_vec, vlmax);
    vint16m4_t vout16_2;
    qcp_p_vfncvt_x_f_w_i16m4(&vout16_2, &vout_fp2, vlmax);
    vint8m2_t vout2;
    qcp_p_vnclip_wx_i8m2(&vout2, &vout16_2, 0, __RISCV_VXRM_RDN, vlmax);
    if (!skip_min) { vint8m2_t qcpv_t3; qcp_p_vmax_vx_i8m2(&qcpv_t3, &vout2, out_min, vlmax); qcp_p_copy_vint8m2_t(&vout2, &qcpv_t3); }
    if (!skip_max) { vint8m2_t qcpv_t4; qcp_p_vmin_vx_i8m2(&qcpv_t4, &vout2, out_max, vlmax); qcp_p_copy_vint8m2_t(&vout2, &qcpv_t4); }
    qcp_p_vse8_v_i8m2(output + vlmax, &vout2, vlmax);

    input_a += 2 * vlmax;
    input_b += 2 * vlmax;
    output += 2 * vlmax;
  }

  // Tail Handling Loop
  while (batch > 0) {
    size_t vl = __riscv_vsetvl_e8m2(batch);
    vint8m2_t va;
    qcp_p_vle8_v_i8m2(&va, input_a, vl);
    vint8m2_t vb;
    qcp_p_vle8_v_i8m2(&vb, input_b, vl);
    vint16m4_t vxa;
    qcp_p_vwsub_vx_i16m4(&vxa, &va, a_zp, vl);
    vint16m4_t vxb;
    qcp_p_vwsub_vx_i16m4(&vxb, &vb, b_zp, vl);
    vint32m8_t vacc;
    qcp_p_vwmul_vv_i32m8(&vacc, &vxa, &vxb, vl);
    vfloat32m8_t vfpacc;
    qcp_p_vfcvt_f_x_v_f32m8(&vfpacc, &vacc, vl);
    vfloat32m8_t vout_fp;
    qcp_p_vfmadd_vf_f32m8(&vout_fp, &vfpacc, scale, &vout_zp_vec, vl);
    vint16m4_t vout16;
    qcp_p_vfncvt_x_f_w_i16m4(&vout16, &vout_fp, vl);
    vint8m2_t vout;
    qcp_p_vnclip_wx_i8m2(&vout, &vout16, 0, __RISCV_VXRM_RDN, vl);
    if (!skip_min) { vint8m2_t qcpv_t5; qcp_p_vmax_vx_i8m2(&qcpv_t5, &vout, out_min, vl); qcp_p_copy_vint8m2_t(&vout, &qcpv_t5); }
    if (!skip_max) { vint8m2_t qcpv_t6; qcp_p_vmin_vx_i8m2(&qcpv_t6, &vout, out_max, vl); qcp_p_copy_vint8m2_t(&vout, &qcpv_t6); }
    qcp_p_vse8_v_i8m2(output, &vout, vl);

    input_a += vl;
    input_b += vl;
    output += vl;
    batch -= vl;
  }
}
