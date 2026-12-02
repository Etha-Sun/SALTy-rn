#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
#include <riscv_vector.h>
#include <stddef.h>
#include <stdint.h>
#include <assert.h>

void test_rvv(
    size_t batch,
    const int8_t* input,
    int8_t* output,
    const struct xnn_qs8_cvt_params* restrict params) XNN_OOB_READS
{
  assert(batch != 0);
  assert(batch % sizeof(int8_t) == 0);
  assert(input != NULL);
  assert(output != NULL);

  // [VEKTO-V-candidate] BOPT-005: preserve NEON shift and saturation order.
  const int8_t input_zero_point = (int8_t) params->scalar.input_zero_point;
  const int16_t negative_multiplier = (int16_t) (-params->scalar.multiplier);
  const int8_t output_zero_point = (int8_t) params->scalar.output_zero_point;

  const int8_t* input_end = input + batch;

  if (input < input_end) {
    // Prologue: Load the first chunk
    size_t vl = __riscv_vsetvl_e8m4((size_t)(input_end - input));
    vint8m4_t vx;
    qcp_p_vle8_v_i8m4(&vx, input, vl);
    input += vl;

    while (input < input_end) {
      // VXS Sequencer: Compute current chunk
      vint16m8_t vacc;
      qcp_p_vwsub_vx_i16m8(&vacc, &vx, input_zero_point, vl);
      vint16m8_t qcpv_t1;
      qcp_p_vrsub_vx_i16m8(&qcpv_t1, &vacc, 0, vl);
      qcp_p_copy_vint16m8_t(&vacc, &qcpv_t1);
      vint16m8_t qcpv_t2;
      qcp_p_vsll_vx_i16m8(&qcpv_t2, &vacc, 7, vl);
      qcp_p_copy_vint16m8_t(&vacc, &qcpv_t2);
      vint16m8_t qcpv_t3;
      qcp_p_vsmul_vx_i16m8(&qcpv_t3, &vacc, negative_multiplier, __RISCV_VXRM_RNU, vl);
      qcp_p_copy_vint16m8_t(&vacc, &qcpv_t3);
      vint16m8_t qcpv_t4;
      qcp_p_vsadd_vx_i16m8(&qcpv_t4, &vacc, output_zero_point, vl);
      qcp_p_copy_vint16m8_t(&vacc, &qcpv_t4);
      vint8m4_t vy;
      qcp_p_vnclip_wx_i8m4(&vy, &vacc, 0, __RISCV_VXRM_RDN, vl);

      // VSS Sequencer: Store current chunk
      qcp_p_vse8_v_i8m4(output, &vy, vl);
      output += vl;

      // VLS Sequencer: Load-Ahead / Prefetch next chunk
      // This overlaps with the ongoing VXS computation and VSS store operations
      vl = __riscv_vsetvl_e8m4((size_t)(input_end - input));
      qcp_p_vle8_v_i8m4(&vx, input, vl);
      input += vl;
    }

    // Epilogue: Compute and store the final chunk
    vint16m8_t vacc;
    qcp_p_vwsub_vx_i16m8(&vacc, &vx, input_zero_point, vl);
    vint16m8_t qcpv_t5;
    qcp_p_vrsub_vx_i16m8(&qcpv_t5, &vacc, 0, vl);
    qcp_p_copy_vint16m8_t(&vacc, &qcpv_t5);
    vint16m8_t qcpv_t6;
    qcp_p_vsll_vx_i16m8(&qcpv_t6, &vacc, 7, vl);
    qcp_p_copy_vint16m8_t(&vacc, &qcpv_t6);
    vint16m8_t qcpv_t7;
    qcp_p_vsmul_vx_i16m8(&qcpv_t7, &vacc, negative_multiplier, __RISCV_VXRM_RNU, vl);
    qcp_p_copy_vint16m8_t(&vacc, &qcpv_t7);
    vint16m8_t qcpv_t8;
    qcp_p_vsadd_vx_i16m8(&qcpv_t8, &vacc, output_zero_point, vl);
    qcp_p_copy_vint16m8_t(&vacc, &qcpv_t8);
    vint8m4_t vy;
    qcp_p_vnclip_wx_i8m4(&vy, &vacc, 0, __RISCV_VXRM_RDN, vl);

    // VSS Sequencer: Final store
    qcp_p_vse8_v_i8m4(output, &vy, vl);
  }
}
