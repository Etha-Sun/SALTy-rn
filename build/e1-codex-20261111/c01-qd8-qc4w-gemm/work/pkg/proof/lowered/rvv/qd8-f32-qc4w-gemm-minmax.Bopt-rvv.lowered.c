#include "qcp_rvv_ptr_ops.h"  /* inserted by rvv_ptr_lower */
#include <riscv_vector.h>
#include <assert.h>
#include <stdint.h>
#include <stddef.h>

void test_rvv(
    size_t mr,
    size_t nc,
    size_t kc,
    const int8_t* restrict a,
    size_t a_stride,
    const void* restrict w,
    float* restrict c,
    size_t cm_stride,
    size_t cn_stride,
    const struct xnn_f32_qc4w_minmax_params* restrict params,
    const struct xnn_qd8_quantization_params* restrict quantization_params) XNN_OOB_READS
{
  assert(mr <= 1);
  assert(nc != 0);
  assert(kc != 0);
  assert(a != NULL);
  assert(w != NULL);
  assert(c != NULL);

  const int8_t* a0 = a;
  float* c0 = c;
  
  // Weights are padded to even kc in this micro-kernel
  kc = (kc + 1) & ~((size_t)1);

  // Layout per 16-column tile: 
  // 16 ksums (64B) + 16-col weights (8B * kc) + 16 scales (64B) + 16 biases (64B)
  const size_t bytes_per_tile = 192 + 8 * kc;
  const int32_t zp0 = quantization_params[0].zero_point;
  const float inv_scale0 = quantization_params[0].inv_scale;
  const float min_val = params->scalar.min;
  const float max_val = params->scalar.max;

  // Strategy 17: Balanced LMUL selection.
  while (nc >= 32) {
    const uint8_t* w0_base = (const uint8_t*)w;
    const uint8_t* w1_base = w0_base + bytes_per_tile;
    
    // Set vector length for 32-bit elements, LMUL=4
    size_t vl = __riscv_vsetvl_e32m4(16);

    // Initial k-sums with zero-point multiplication
    vint32m4_t vacc0;
    vint32m4_t qcpv_t1;
    qcp_p_vle32_v_i32m4(&qcpv_t1, (const int32_t*)w0_base, vl);
    qcp_p_vmul_vx_i32m4(&vacc0, &qcpv_t1, zp0, vl);
    vint32m4_t vacc1;
    vint32m4_t qcpv_t2;
    qcp_p_vle32_v_i32m4(&qcpv_t2, (const int32_t*)w1_base, vl);
    qcp_p_vmul_vx_i32m4(&vacc1, &qcpv_t2, zp0, vl);

    const int8_t* ak = a0;
    const int8_t* w0_w = (const int8_t*)(w0_base + 64);
    const int8_t* w1_w = (const int8_t*)(w1_base + 64);
    
    // Prologue for weight loading; double buffering will follow in the loop
    vint8m1_t wb0;
    qcp_p_vle8_v_i8m1(&wb0, w0_w, vl);
    vint8m1_t wb1;
    qcp_p_vle8_v_i8m1(&wb1, w1_w, vl);
    w0_w += 16; w1_w += 16;

    for (size_t k = 0; k < kc; k += 2) {
      const int8_t a_v0 = ak[0];
      const int8_t a_v1 = ak[1];
      ak += 2;

      // Unpack 4-bit weights. Shifting left by 4 keeps nibbles in the high part of 
      // the byte, allowing sign-extension to handle the arithmetic correctly 
      // if we shift the final accumulator back down.
      vint8m1_t low0;
      qcp_p_vsll_vx_i8m1(&low0, &wb0, 4, vl);
      vint8m1_t low1;
      qcp_p_vsll_vx_i8m1(&low1, &wb1, 4, vl);
      vint8m1_t high0;
      qcp_p_vand_vx_i8m1(&high0, &wb0, (int8_t)0xF0, vl);
      vint8m1_t high1;
      qcp_p_vand_vx_i8m1(&high1, &wb1, (int8_t)0xF0, vl);

      // Overlap: load weights for the next k-step iteration (VLS) while current VXS work is in flight
      if (k + 2 < kc) {
        qcp_p_vle8_v_i8m1(&wb0, w0_w, vl);
        qcp_p_vle8_v_i8m1(&wb1, w1_w, vl);
        w0_w += 16; w1_w += 16;
      }

      // Strategy 9: Use widening arithmetic to avoid explicit sign extensions.
      // vwmul handles i8->i16 widening, vwadd handles i32+i16->i32 widening.
      vint16m2_t p0_0;
      qcp_p_vwmul_vx_i16m2(&p0_0, &low0, a_v0, vl);
      vint16m2_t p1_0;
      qcp_p_vwmul_vx_i16m2(&p1_0, &low1, a_v0, vl);
      vint16m2_t p0_1;
      qcp_p_vwmul_vx_i16m2(&p0_1, &high0, a_v1, vl);
      vint16m2_t p1_1;
      qcp_p_vwmul_vx_i16m2(&p1_1, &high1, a_v1, vl);

      vint32m4_t qcpv_t3;
      qcp_p_vwadd_wv_i32m4(&qcpv_t3, &vacc0, &p0_0, vl);
      qcp_p_copy_vint32m4_t(&vacc0, &qcpv_t3);
      vint32m4_t qcpv_t4;
      qcp_p_vwadd_wv_i32m4(&qcpv_t4, &vacc1, &p1_0, vl);
      qcp_p_copy_vint32m4_t(&vacc1, &qcpv_t4);
      vint32m4_t qcpv_t5;
      qcp_p_vwadd_wv_i32m4(&qcpv_t5, &vacc0, &p0_1, vl);
      qcp_p_copy_vint32m4_t(&vacc0, &qcpv_t5);
      vint32m4_t qcpv_t6;
      qcp_p_vwadd_wv_i32m4(&qcpv_t6, &vacc1, &p1_1, vl);
      qcp_p_copy_vint32m4_t(&vacc1, &qcpv_t6);
    }

    // Adjust accumulators for the high-nibble arithmetic trick and convert to FP
    vint32m4_t qcpv_t7;
    qcp_p_vsra_vx_i32m4(&qcpv_t7, &vacc0, 4, vl);
    qcp_p_copy_vint32m4_t(&vacc0, &qcpv_t7);
    vint32m4_t qcpv_t8;
    qcp_p_vsra_vx_i32m4(&qcpv_t8, &vacc1, 4, vl);
    qcp_p_copy_vint32m4_t(&vacc1, &qcpv_t8);

    vfloat32m4_t vout0;
    qcp_p_vfcvt_f_x_v_f32m4(&vout0, &vacc0, vl);
    vfloat32m4_t vout1;
    qcp_p_vfcvt_f_x_v_f32m4(&vout1, &vacc1, vl);

    vfloat32m4_t qcpv_t9;
    qcp_p_vfmul_vf_f32m4(&qcpv_t9, &vout0, inv_scale0, vl);
    qcp_p_copy_vfloat32m4_t(&vout0, &qcpv_t9);
    vfloat32m4_t qcpv_t10;
    qcp_p_vfmul_vf_f32m4(&qcpv_t10, &vout1, inv_scale0, vl);
    qcp_p_copy_vfloat32m4_t(&vout1, &qcpv_t10);

    // Load scales and biases from the weight buffer
    const float* w0_sb = (const float*)(w0_base + 64 + 8 * kc);
    const float* w1_sb = (const float*)(w1_base + 64 + 8 * kc);

    vfloat32m4_t qcpv_t11;
    vfloat32m4_t qcpv_t12;
    qcp_p_vle32_v_f32m4(&qcpv_t12, w0_sb + 16, vl);
    vfloat32m4_t qcpv_t13;
    qcp_p_vle32_v_f32m4(&qcpv_t13, w0_sb, vl);
    qcp_p_vfmacc_vv_f32m4(&qcpv_t11, &qcpv_t12, &vout0, &qcpv_t13, vl);
    qcp_p_copy_vfloat32m4_t(&vout0, &qcpv_t11);
    vfloat32m4_t qcpv_t14;
    vfloat32m4_t qcpv_t15;
    qcp_p_vle32_v_f32m4(&qcpv_t15, w1_sb + 16, vl);
    vfloat32m4_t qcpv_t16;
    qcp_p_vle32_v_f32m4(&qcpv_t16, w1_sb, vl);
    qcp_p_vfmacc_vv_f32m4(&qcpv_t14, &qcpv_t15, &vout1, &qcpv_t16, vl);
    qcp_p_copy_vfloat32m4_t(&vout1, &qcpv_t14);

    // Apply min/max clamping
    vfloat32m4_t qcpv_t17;
    qcp_p_vfmax_vf_f32m4(&qcpv_t17, &vout0, min_val, vl);
    qcp_p_vfmin_vf_f32m4(&vout0, &qcpv_t17, max_val, vl);
    vfloat32m4_t qcpv_t18;
    qcp_p_vfmax_vf_f32m4(&qcpv_t18, &vout1, min_val, vl);
    qcp_p_vfmin_vf_f32m4(&vout1, &qcpv_t18, max_val, vl);

    // Store results back to memory. 
    qcp_p_vse32_v_f32m4(c0, &vout0, vl);
    float* c1 = (float*)((uintptr_t)c0 + cn_stride);
    qcp_p_vse32_v_f32m4(c1, &vout1, vl);

    // Update pointers for the next pair of tiles
    c0 = (float*)((uintptr_t)c1 + cn_stride);
    w = (const void*)(w1_base + bytes_per_tile);
    nc -= 32;
  }

  // Cleanup loop for remaining columns (< 32), using the same LMUL=4 strategy
  while (nc > 0) {
    size_t vl = __riscv_vsetvl_e32m4(nc < 16 ? nc : 16);
    const uint8_t* w_base = (const uint8_t*)w;
    
    vint32m4_t vacc;
    vint32m4_t qcpv_t19;
    qcp_p_vle32_v_i32m4(&qcpv_t19, (const int32_t*)w_base, vl);
    qcp_p_vmul_vx_i32m4(&vacc, &qcpv_t19, zp0, vl);
    
    const int8_t* ak = a0;
    const int8_t* w_w = (const int8_t*)(w_base + 64);
    vint8m1_t wb;
    qcp_p_vle8_v_i8m1(&wb, w_w, vl);
    w_w += 16;

    for (size_t k = 0; k < kc; k += 2) {
      const int8_t a_v0 = ak[0];
      const int8_t a_v1 = ak[1];
      ak += 2;
      
      vint8m1_t low;
      qcp_p_vsll_vx_i8m1(&low, &wb, 4, vl);
      vint8m1_t high;
      qcp_p_vand_vx_i8m1(&high, &wb, (int8_t)0xF0, vl);
      
      if (k + 2 < kc) {
        qcp_p_vle8_v_i8m1(&wb, w_w, vl);
        w_w += 16;
      }
      
      vint32m4_t qcpv_t20;
      vint16m2_t qcpv_t21;
      qcp_p_vwmul_vx_i16m2(&qcpv_t21, &low, a_v0, vl);
      qcp_p_vwadd_wv_i32m4(&qcpv_t20, &vacc, &qcpv_t21, vl);
      qcp_p_copy_vint32m4_t(&vacc, &qcpv_t20);
      vint32m4_t qcpv_t22;
      vint16m2_t qcpv_t23;
      qcp_p_vwmul_vx_i16m2(&qcpv_t23, &high, a_v1, vl);
      qcp_p_vwadd_wv_i32m4(&qcpv_t22, &vacc, &qcpv_t23, vl);
      qcp_p_copy_vint32m4_t(&vacc, &qcpv_t22);
    }
    
    vint32m4_t qcpv_t24;
    qcp_p_vsra_vx_i32m4(&qcpv_t24, &vacc, 4, vl);
    qcp_p_copy_vint32m4_t(&vacc, &qcpv_t24);
    vfloat32m4_t vout;
    vfloat32m4_t qcpv_t25;
    qcp_p_vfcvt_f_x_v_f32m4(&qcpv_t25, &vacc, vl);
    qcp_p_vfmul_vf_f32m4(&vout, &qcpv_t25, inv_scale0, vl);
    
    const float* w_sb = (const float*)(w_base + 64 + 8 * kc);
    
    vfloat32m4_t qcpv_t26;
    vfloat32m4_t qcpv_t27;
    qcp_p_vle32_v_f32m4(&qcpv_t27, w_sb + 16, vl);
    vfloat32m4_t qcpv_t28;
    qcp_p_vle32_v_f32m4(&qcpv_t28, w_sb, vl);
    qcp_p_vfmacc_vv_f32m4(&qcpv_t26, &qcpv_t27, &vout, &qcpv_t28, vl);
    qcp_p_copy_vfloat32m4_t(&vout, &qcpv_t26);
    vfloat32m4_t qcpv_t29;
    qcp_p_vfmax_vf_f32m4(&qcpv_t29, &vout, min_val, vl);
    qcp_p_vfmin_vf_f32m4(&vout, &qcpv_t29, max_val, vl);
    
    qcp_p_vse32_v_f32m4(c0, &vout, vl);
    c0 = (float*)((uintptr_t)c0 + cn_stride);
    w = (const void*)(w_base + bytes_per_tile);
    nc -= vl;
  }
}
