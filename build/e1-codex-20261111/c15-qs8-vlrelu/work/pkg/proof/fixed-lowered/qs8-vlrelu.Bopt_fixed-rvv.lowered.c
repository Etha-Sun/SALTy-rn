#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
#include <riscv_vector.h>
#include <stddef.h>
#include <stdint.h>
#include <assert.h>

struct xnn_qs8_lrelu_params {
  struct {
    int32_t input_zero_point;
    int32_t positive_multiplier;
    int32_t negative_multiplier;
    int32_t output_zero_point;
  } scalar;
};

/**
 * Optimized Leaky ReLU for Saturn RVV Microarchitecture.
 * Employs a Three-Stage Software Pipeline (Load i+1, Compute i, Store i-1)
 * to maximize utilization of independent VLS, VXS, and VSS sequencers.
 */
void test_rvv(
    size_t batch,
    const int8_t* input,
    int8_t* output,
    const struct xnn_qs8_lrelu_params* restrict params)
{
  assert(batch != 0);
  assert(input != NULL);
  assert(output != NULL);

  // Extract scalar parameters
  const int8_t izp8 = (int8_t) params->scalar.input_zero_point;
  const int16_t positive_multiplier = (int16_t) (-params->scalar.positive_multiplier);
  const int16_t negative_multiplier = (int16_t) (-params->scalar.negative_multiplier);
  const int16_t output_zero_point = (int16_t) params->scalar.output_zero_point;

  // Hoist vector constants. Using LMUL=8 for 16-bit intermediate values
  // increases chime length to hide pipeline latencies (e.g., 4-stage multipliers).
  const size_t vlmax16 = __riscv_vsetvlmax_e16m8();
  vint16m8_t vneg_mult;
  qcp_p_vmv_v_x_i16m8(&vneg_mult, negative_multiplier, vlmax16);

  // --- Pipeline Stage 1: Load Initial Chunk (Chunk 0) ---
  size_t vl_c = __riscv_vsetvl_e8m4(batch);
  vint8m4_t vx_c;
  qcp_p_vle8_v_i8m4(&vx_c, input, vl_c);
  input += vl_c;
  batch -= vl_c;

  vint8m4_t vy_c;
  size_t vl_n;
  vint8m4_t vx_n;

  if (batch > 0) {
    // --- Pipeline Stage 2: Load Next Chunk (Chunk 1) + Compute Chunk 0 ---
    vl_n = __riscv_vsetvl_e8m4(batch);
    qcp_p_vle8_v_i8m4(&vx_n, input, vl_n);
    input += vl_n;
    batch -= vl_n;

    // VXS: Arithmetic chain for Chunk 0
    vbool2_t vmask_c;
    qcp_p_vmsgt_vx_i8m4_b2(&vmask_c, &vx_c, izp8, vl_c);
    vint16m8_t vacc_c;
    qcp_p_vwsub_vx_i16m8(&vacc_c, &vx_c, izp8, vl_c);
    vint16m8_t vmult_c;
    qcp_p_vmerge_vxm_i16m8(&vmult_c, &vneg_mult, positive_multiplier, &vmask_c, vl_c);
    vint16m8_t qcpv_t1;
    qcp_p_vrsub_vx_i16m8(&qcpv_t1, &vacc_c, 0, vl_c);
    qcp_p_copy_vint16m8_t(&vacc_c, &qcpv_t1);
    vint16m8_t qcpv_t2;
    qcp_p_vsll_vx_i16m8(&qcpv_t2, &vacc_c, 7, vl_c);
    qcp_p_copy_vint16m8_t(&vacc_c, &qcpv_t2);
    vint16m8_t qcpv_t3;
    qcp_p_vsmul_vv_i16m8(&qcpv_t3, &vacc_c, &vmult_c, __RISCV_VXRM_RNU, vl_c);
    qcp_p_copy_vint16m8_t(&vacc_c, &qcpv_t3);
    vint16m8_t qcpv_t4;
    qcp_p_vsadd_vx_i16m8(&qcpv_t4, &vacc_c, output_zero_point, vl_c);
    qcp_p_copy_vint16m8_t(&vacc_c, &qcpv_t4);
    qcp_p_vnclip_wx_i8m4(&vy_c, &vacc_c, 0, __RISCV_VXRM_RNU, vl_c);

    // --- Pipeline Stage 3: Main Loop (Interleaved Load/Compute/Store) ---
    while (batch > 0) {
      // 1. VSS: Store result of Chunk i-1
      qcp_p_vse8_v_i8m4(output, &vy_c, vl_c);
      output += vl_c;

      // 2. VXS: Start Compute Chunk i (Compare and Widen)
      vbool2_t vmask_n;
      qcp_p_vmsgt_vx_i8m4_b2(&vmask_n, &vx_n, izp8, vl_n);
      vint16m8_t vacc_n;
      qcp_p_vwsub_vx_i16m8(&vacc_n, &vx_n, izp8, vl_n);

      // 3. VLS: Load Chunk i+1 (Interleaved to overlap with VXS/VSS)
      size_t vl_next = __riscv_vsetvl_e8m4(batch);
      vint8m4_t vx_next;
      qcp_p_vle8_v_i8m4(&vx_next, input, vl_next);
      input += vl_next;
      batch -= vl_next;

      // 4. VXS: Finish Compute Chunk i
      vint16m8_t vmult_n;
      qcp_p_vmerge_vxm_i16m8(&vmult_n, &vneg_mult, positive_multiplier, &vmask_n, vl_n);
      vint16m8_t qcpv_t5;
      qcp_p_vrsub_vx_i16m8(&qcpv_t5, &vacc_n, 0, vl_n);
      qcp_p_copy_vint16m8_t(&vacc_n, &qcpv_t5);
      vint16m8_t qcpv_t6;
      qcp_p_vsll_vx_i16m8(&qcpv_t6, &vacc_n, 7, vl_n);
      qcp_p_copy_vint16m8_t(&vacc_n, &qcpv_t6);
      vint16m8_t qcpv_t7;
      qcp_p_vsmul_vv_i16m8(&qcpv_t7, &vacc_n, &vmult_n, __RISCV_VXRM_RNU, vl_n);
      qcp_p_copy_vint16m8_t(&vacc_n, &qcpv_t7);
      vint16m8_t qcpv_t8;
      qcp_p_vsadd_vx_i16m8(&qcpv_t8, &vacc_n, output_zero_point, vl_n);
      qcp_p_copy_vint16m8_t(&vacc_n, &qcpv_t8);
      vint8m4_t vy_n;
      qcp_p_vnclip_wx_i8m4(&vy_n, &vacc_n, 0, __RISCV_VXRM_RNU, vl_n);

      // Rotate pipeline pointers
      vl_c = vl_n;
      qcp_p_copy_vint8m4_t(&vy_c, &vy_n);
      vl_n = vl_next;
      qcp_p_copy_vint8m4_t(&vx_n, &vx_next);
    }

    // --- Stage 4: Drain Pipeline ---
    // Store pen-ultimate computed chunk
    qcp_p_vse8_v_i8m4(output, &vy_c, vl_c);
    output += vl_c;

    // Compute and Store final chunk
    vbool2_t vmask_f;
    qcp_p_vmsgt_vx_i8m4_b2(&vmask_f, &vx_n, izp8, vl_n);
    vint16m8_t vacc_f;
    qcp_p_vwsub_vx_i16m8(&vacc_f, &vx_n, izp8, vl_n);
    vint16m8_t vmult_f;
    qcp_p_vmerge_vxm_i16m8(&vmult_f, &vneg_mult, positive_multiplier, &vmask_f, vl_n);
    vint16m8_t qcpv_t9;
    qcp_p_vrsub_vx_i16m8(&qcpv_t9, &vacc_f, 0, vl_n);
    qcp_p_copy_vint16m8_t(&vacc_f, &qcpv_t9);
    vint16m8_t qcpv_t10;
    qcp_p_vsll_vx_i16m8(&qcpv_t10, &vacc_f, 7, vl_n);
    qcp_p_copy_vint16m8_t(&vacc_f, &qcpv_t10);
    vint16m8_t qcpv_t11;
    qcp_p_vsmul_vv_i16m8(&qcpv_t11, &vacc_f, &vmult_f, __RISCV_VXRM_RNU, vl_n);
    qcp_p_copy_vint16m8_t(&vacc_f, &qcpv_t11);
    vint16m8_t qcpv_t12;
    qcp_p_vsadd_vx_i16m8(&qcpv_t12, &vacc_f, output_zero_point, vl_n);
    qcp_p_copy_vint16m8_t(&vacc_f, &qcpv_t12);
    vint8m4_t vy_f;
    qcp_p_vnclip_wx_i8m4(&vy_f, &vacc_f, 0, __RISCV_VXRM_RNU, vl_n);
    qcp_p_vse8_v_i8m4(output, &vy_f, vl_n);

  } else {
    // Single chunk case (batch <= VLMAX)
    vbool2_t vmask_c;
    qcp_p_vmsgt_vx_i8m4_b2(&vmask_c, &vx_c, izp8, vl_c);
    vint16m8_t vacc_c;
    qcp_p_vwsub_vx_i16m8(&vacc_c, &vx_c, izp8, vl_c);
    vint16m8_t vmult_c;
    qcp_p_vmerge_vxm_i16m8(&vmult_c, &vneg_mult, positive_multiplier, &vmask_c, vl_c);
    vint16m8_t qcpv_t13;
    qcp_p_vrsub_vx_i16m8(&qcpv_t13, &vacc_c, 0, vl_c);
    qcp_p_copy_vint16m8_t(&vacc_c, &qcpv_t13);
    vint16m8_t qcpv_t14;
    qcp_p_vsll_vx_i16m8(&qcpv_t14, &vacc_c, 7, vl_c);
    qcp_p_copy_vint16m8_t(&vacc_c, &qcpv_t14);
    vint16m8_t qcpv_t15;
    qcp_p_vsmul_vv_i16m8(&qcpv_t15, &vacc_c, &vmult_c, __RISCV_VXRM_RNU, vl_c);
    qcp_p_copy_vint16m8_t(&vacc_c, &qcpv_t15);
    vint16m8_t qcpv_t16;
    qcp_p_vsadd_vx_i16m8(&qcpv_t16, &vacc_c, output_zero_point, vl_c);
    qcp_p_copy_vint16m8_t(&vacc_c, &qcpv_t16);
    vint8m4_t vy_single;
    qcp_p_vnclip_wx_i8m4(&vy_single, &vacc_c, 0, __RISCV_VXRM_RNU, vl_c);
    qcp_p_vse8_v_i8m4(output, &vy_single, vl_c);
  }
}

