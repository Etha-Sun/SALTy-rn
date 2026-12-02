#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
#include <riscv_vector.h>
#include <stddef.h>
#include <stdint.h>
#include <assert.h>

void test_rvv(
    size_t batch,
    const uint8_t* input_a,
    const uint8_t* input_b,
    uint8_t* output,
    const struct xnn_qu8_add_minmax_params* restrict params) XNN_OOB_READS
{
  assert(batch != 0);
  assert(input_a != NULL);
  assert(input_b != NULL);
  assert(output != NULL);

  const uint8_t a_zp = params->scalar.a_zero_point;
  const uint8_t b_zp = params->scalar.b_zero_point;
  const int32_t a_mult = params->scalar.a_multiplier;
  const int32_t b_mult = params->scalar.b_multiplier;
  const int32_t shift = params->scalar.shift;
  const int32_t out_zp = (int32_t)params->scalar.output_zero_point;
  const uint8_t out_min = params->scalar.output_min;
  const uint8_t out_max = params->scalar.output_max;

  // Base bias calculation: - (a_zero_point * a_multiplier + b_zero_point * b_multiplier)
  // Using modulo 2^32 arithmetic handles any potential overflow natively.
  const int32_t bias = (int32_t)(-(uint32_t)a_zp * (uint32_t)a_mult - (uint32_t)b_zp * (uint32_t)b_mult);

  // OPTIMIZATION: Loop unswitching and kernel specialization.
  // When a_mult == b_mult, we can pre-add the 8-bit inputs using a widening add.
  // This reduces the number of 3-cycle MulPipe instructions per loop by 50%.
  if (shift >= 0) {
    const int32_t rounding_const = (shift > 0) ? (1 << (shift - 1)) : 0;
    const int32_t fused_bias = bias + rounding_const;
    
    const size_t vlmax = __riscv_vsetvlmax_e32m8();
    vint32m8_t vfbias;
    qcp_p_vmv_v_x_i32m8(&vfbias, fused_bias, vlmax);

    if (a_mult == b_mult) {
      // Specialized path for symmetric multipliers
      while (batch > 0) {
        const size_t vl = __riscv_vsetvl_e8m2(batch);

        vuint8m2_t va8;
        qcp_p_vle8_v_u8m2(&va8, input_a, vl);
        vuint8m2_t vb8;
        qcp_p_vle8_v_u8m2(&vb8, input_b, vl);

        // Pre-add inputs: u8 + u8 -> u16 (vwaddu uses IntPipe, 1 cycle)
        vuint16m4_t vsum16;
        qcp_p_vwaddu_vv_u16m4(&vsum16, &va8, &vb8, vl);
        // Extend to 32-bit (vzext uses IntPipe, 1 cycle)
        vuint32m8_t vsum32_u;
        qcp_p_vzext_vf2_u32m8(&vsum32_u, &vsum16, vl);
        vint32m8_t vsum32;
        qcp_p_vreinterpret_v_u32m8_i32m8(&vsum32, &vsum32_u);

        // Single multiplication: vacc = (vsum32 * a_mult) + fused_bias (MulPipe, 3 cycles)
        vint32m8_t vacc;
        qcp_p_vmadd_vx_i32m8(&vacc, &vsum32, a_mult, &vfbias, vl);

        vint16m4_t vacc16;
        qcp_p_vnclip_wx_i16m4(&vacc16, &vacc, (size_t)shift, __RISCV_VXRM_RDN, vl);
        vint16m4_t qcpv_t1;
        qcp_p_vsadd_vx_i16m4(&qcpv_t1, &vacc16, (int16_t)out_zp, vl);
        qcp_p_copy_vint16m4_t(&vacc16, &qcpv_t1);
        vint16m4_t qcpv_t2;
        qcp_p_vmax_vx_i16m4(&qcpv_t2, &vacc16, 0, vl);
        qcp_p_copy_vint16m4_t(&vacc16, &qcpv_t2);
        vuint16m4_t vacc16_u;
        qcp_p_vreinterpret_v_i16m4_u16m4(&vacc16_u, &vacc16);
        vuint8m2_t vout;
        qcp_p_vnclipu_wx_u8m2(&vout, &vacc16_u, 0, __RISCV_VXRM_RDN, vl);

        vuint8m2_t qcpv_t3;
        qcp_p_vmaxu_vx_u8m2(&qcpv_t3, &vout, out_min, vl);
        qcp_p_copy_vuint8m2_t(&vout, &qcpv_t3);
        vuint8m2_t qcpv_t4;
        qcp_p_vminu_vx_u8m2(&qcpv_t4, &vout, out_max, vl);
        qcp_p_copy_vuint8m2_t(&vout, &qcpv_t4);

        qcp_p_vse8_v_u8m2(output, &vout, vl);

        input_a += vl;
        input_b += vl;
        output += vl;
        batch -= vl;
      }
    } else {
      // Fallback path for differing multipliers
      while (batch > 0) {
        const size_t vl = __riscv_vsetvl_e8m2(batch);
        vuint8m2_t va8;
        qcp_p_vle8_v_u8m2(&va8, input_a, vl);
        vuint8m2_t vb8;
        qcp_p_vle8_v_u8m2(&vb8, input_b, vl);

        vuint32m8_t va32_u;
        qcp_p_vzext_vf4_u32m8(&va32_u, &va8, vl);
        vint32m8_t va32;
        qcp_p_vreinterpret_v_u32m8_i32m8(&va32, &va32_u);
        vint32m8_t vacc;
        qcp_p_vmadd_vx_i32m8(&vacc, &va32, a_mult, &vfbias, vl);

        vuint32m8_t vb32_u;
        qcp_p_vzext_vf4_u32m8(&vb32_u, &vb8, vl);
        vint32m8_t vb32;
        qcp_p_vreinterpret_v_u32m8_i32m8(&vb32, &vb32_u);
        vint32m8_t qcpv_t5;
        qcp_p_vmacc_vx_i32m8(&qcpv_t5, &vacc, b_mult, &vb32, vl);
        qcp_p_copy_vint32m8_t(&vacc, &qcpv_t5);

        vint16m4_t vacc16;
        qcp_p_vnclip_wx_i16m4(&vacc16, &vacc, (size_t)shift, __RISCV_VXRM_RDN, vl);
        vint16m4_t qcpv_t6;
        qcp_p_vsadd_vx_i16m4(&qcpv_t6, &vacc16, (int16_t)out_zp, vl);
        qcp_p_copy_vint16m4_t(&vacc16, &qcpv_t6);
        vint16m4_t qcpv_t7;
        qcp_p_vmax_vx_i16m4(&qcpv_t7, &vacc16, 0, vl);
        qcp_p_copy_vint16m4_t(&vacc16, &qcpv_t7);
        vuint16m4_t vacc16_u;
        qcp_p_vreinterpret_v_i16m4_u16m4(&vacc16_u, &vacc16);
        vuint8m2_t vout;
        qcp_p_vnclipu_wx_u8m2(&vout, &vacc16_u, 0, __RISCV_VXRM_RDN, vl);

        vuint8m2_t qcpv_t8;
        qcp_p_vmaxu_vx_u8m2(&qcpv_t8, &vout, out_min, vl);
        qcp_p_copy_vuint8m2_t(&vout, &qcpv_t8);
        vuint8m2_t qcpv_t9;
        qcp_p_vminu_vx_u8m2(&qcpv_t9, &vout, out_max, vl);
        qcp_p_copy_vuint8m2_t(&vout, &qcpv_t9);

        qcp_p_vse8_v_u8m2(output, &vout, vl);

        input_a += vl;
        input_b += vl;
        output += vl;
        batch -= vl;
      }
    }
  } else {
    // shift < 0
    const int32_t s = (int32_t)-(uint32_t)shift;
    const int32_t fused_a_mult = a_mult << s;
    const int32_t fused_b_mult = b_mult << s;
    const int32_t fused_bias = (bias << s);

    const size_t vlmax = __riscv_vsetvlmax_e32m8();
    vint32m8_t vfbias;
    qcp_p_vmv_v_x_i32m8(&vfbias, fused_bias, vlmax);

    if (a_mult == b_mult) {
      while (batch > 0) {
        const size_t vl = __riscv_vsetvl_e8m2(batch);
        vuint8m2_t va8;
        qcp_p_vle8_v_u8m2(&va8, input_a, vl);
        vuint8m2_t vb8;
        qcp_p_vle8_v_u8m2(&vb8, input_b, vl);

        vuint16m4_t vsum16;
        qcp_p_vwaddu_vv_u16m4(&vsum16, &va8, &vb8, vl);
        vuint32m8_t vsum32_u;
        qcp_p_vzext_vf2_u32m8(&vsum32_u, &vsum16, vl);
        vint32m8_t vsum32;
        qcp_p_vreinterpret_v_u32m8_i32m8(&vsum32, &vsum32_u);

        vint32m8_t vacc;
        qcp_p_vmadd_vx_i32m8(&vacc, &vsum32, fused_a_mult, &vfbias, vl);

        vint16m4_t vacc16;
        qcp_p_vnclip_wx_i16m4(&vacc16, &vacc, 0, __RISCV_VXRM_RDN, vl);
        vint16m4_t qcpv_t10;
        qcp_p_vsadd_vx_i16m4(&qcpv_t10, &vacc16, (int16_t)out_zp, vl);
        qcp_p_copy_vint16m4_t(&vacc16, &qcpv_t10);
        vint16m4_t qcpv_t11;
        qcp_p_vmax_vx_i16m4(&qcpv_t11, &vacc16, 0, vl);
        qcp_p_copy_vint16m4_t(&vacc16, &qcpv_t11);
        vuint16m4_t vacc16_u;
        qcp_p_vreinterpret_v_i16m4_u16m4(&vacc16_u, &vacc16);
        vuint8m2_t vout;
        qcp_p_vnclipu_wx_u8m2(&vout, &vacc16_u, 0, __RISCV_VXRM_RDN, vl);

        vuint8m2_t qcpv_t12;
        qcp_p_vmaxu_vx_u8m2(&qcpv_t12, &vout, out_min, vl);
        qcp_p_copy_vuint8m2_t(&vout, &qcpv_t12);
        vuint8m2_t qcpv_t13;
        qcp_p_vminu_vx_u8m2(&qcpv_t13, &vout, out_max, vl);
        qcp_p_copy_vuint8m2_t(&vout, &qcpv_t13);

        qcp_p_vse8_v_u8m2(output, &vout, vl);

        input_a += vl;
        input_b += vl;
        output += vl;
        batch -= vl;
      }
    } else {
      while (batch > 0) {
        const size_t vl = __riscv_vsetvl_e8m2(batch);
        vuint8m2_t va8;
        qcp_p_vle8_v_u8m2(&va8, input_a, vl);
        vuint8m2_t vb8;
        qcp_p_vle8_v_u8m2(&vb8, input_b, vl);

        vuint32m8_t va32_u;
        qcp_p_vzext_vf4_u32m8(&va32_u, &va8, vl);
        vint32m8_t va32;
        qcp_p_vreinterpret_v_u32m8_i32m8(&va32, &va32_u);
        vint32m8_t vacc;
        qcp_p_vmadd_vx_i32m8(&vacc, &va32, fused_a_mult, &vfbias, vl);

        vuint32m8_t vb32_u;
        qcp_p_vzext_vf4_u32m8(&vb32_u, &vb8, vl);
        vint32m8_t vb32;
        qcp_p_vreinterpret_v_u32m8_i32m8(&vb32, &vb32_u);
        vint32m8_t qcpv_t14;
        qcp_p_vmacc_vx_i32m8(&qcpv_t14, &vacc, fused_b_mult, &vb32, vl);
        qcp_p_copy_vint32m8_t(&vacc, &qcpv_t14);

        vint16m4_t vacc16;
        qcp_p_vnclip_wx_i16m4(&vacc16, &vacc, 0, __RISCV_VXRM_RDN, vl);
        vint16m4_t qcpv_t15;
        qcp_p_vsadd_vx_i16m4(&qcpv_t15, &vacc16, (int16_t)out_zp, vl);
        qcp_p_copy_vint16m4_t(&vacc16, &qcpv_t15);
        vint16m4_t qcpv_t16;
        qcp_p_vmax_vx_i16m4(&qcpv_t16, &vacc16, 0, vl);
        qcp_p_copy_vint16m4_t(&vacc16, &qcpv_t16);
        vuint16m4_t vacc16_u;
        qcp_p_vreinterpret_v_i16m4_u16m4(&vacc16_u, &vacc16);
        vuint8m2_t vout;
        qcp_p_vnclipu_wx_u8m2(&vout, &vacc16_u, 0, __RISCV_VXRM_RDN, vl);

        vuint8m2_t qcpv_t17;
        qcp_p_vmaxu_vx_u8m2(&qcpv_t17, &vout, out_min, vl);
        qcp_p_copy_vuint8m2_t(&vout, &qcpv_t17);
        vuint8m2_t qcpv_t18;
        qcp_p_vminu_vx_u8m2(&qcpv_t18, &vout, out_max, vl);
        qcp_p_copy_vuint8m2_t(&vout, &qcpv_t18);

        qcp_p_vse8_v_u8m2(output, &vout, vl);

        input_a += vl;
        input_b += vl;
        output += vl;
        batch -= vl;
      }
    }
  }
}
