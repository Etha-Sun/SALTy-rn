/* Host replay of the exact rule-generated kernel body. */
#include <arm_neon.h>
#include <stdint.h>
#include <stddef.h>
#include <assert.h>
#include "src/xnnpack/common.h"
#include "src/xnnpack/microparams.h"
#include "neon-lowered/qcp_neon_ptr_ops.h"
void qcp_assert(int c) { assert(c); }
void test_neon(
    size_t batch,
    const int8_t* input,
    int8_t* output,
    const struct xnn_qs8_lrelu_params* restrict params)
{
  qcp_assert(batch != 0);
  qcp_assert(batch % sizeof(int8_t) == 0);
  qcp_assert(input != ((void*)0));
  qcp_assert(output != ((void*)0));
  int16x8_t vinput_zero_point;
  qcpo_vdupq_n_s16(&vinput_zero_point, params->scalar.input_zero_point);
  int16x8_t vpositive_multiplier;
  qcpo_vdupq_n_s16(&vpositive_multiplier, -params->scalar.positive_multiplier);
  int16x8_t vnegative_multiplier;
  qcpo_vdupq_n_s16(&vnegative_multiplier, -params->scalar.negative_multiplier);
  int16x8_t voutput_zero_point;
  qcpo_vdupq_n_s16(&voutput_zero_point, params->scalar.output_zero_point);
  for (; batch >= 8 * sizeof(int8_t); batch -= 8 * sizeof(int8_t)) {
    int8x8_t vx;
    qcpo_vld1_s8(&vx, input); input += 8;
    int16x8_t vacc;
    qcpo_vsubw_s8(&vacc, &vinput_zero_point, &vx);
    int16x8_t qcpv_h1;
    qcpo_vmovq_n_s16(&qcpv_h1, 0);
    uint16x8_t vmask;
    qcpo_vcltq_s16(&vmask, &vacc, &qcpv_h1);
    {
      int16x8_t qcpv_t1;
      qcpo_vshlq_n_s16(&qcpv_t1, &vacc, 7);
      qcp_copy_int16x8_t(&vacc, &qcpv_t1);
    }
    int16x8_t vmultiplier;
    qcpo_vbslq_s16(&vmultiplier, &vmask, &vpositive_multiplier, &vnegative_multiplier);
    {
      int16x8_t qcpv_t2;
      qcpo_vqrdmulhq_s16(&qcpv_t2, &vacc, &vmultiplier);
      qcp_copy_int16x8_t(&vacc, &qcpv_t2);
    }
    {
      int16x8_t qcpv_t3;
      qcpo_vqaddq_s16(&qcpv_t3, &vacc, &voutput_zero_point);
      qcp_copy_int16x8_t(&vacc, &qcpv_t3);
    }
    int8x8_t vy;
    qcpo_vqmovn_s16(&vy, &vacc);
    qcpo_vst1_s8(output, &vy); output += 8;
  }
  if (batch != 0) {
    qcp_assert(batch >= 1 * sizeof(int8_t));
    qcp_assert(batch <= 7 * sizeof(int8_t));
    int8x8_t vx;
    qcpo_vld1_s8(&vx, input);
    int16x8_t vacc;
    qcpo_vsubw_s8(&vacc, &vinput_zero_point, &vx);
    int16x8_t qcpv_h2;
    qcpo_vmovq_n_s16(&qcpv_h2, 0);
    uint16x8_t vmask;
    qcpo_vcltq_s16(&vmask, &vacc, &qcpv_h2);
    {
      int16x8_t qcpv_t4;
      qcpo_vshlq_n_s16(&qcpv_t4, &vacc, 7);
      qcp_copy_int16x8_t(&vacc, &qcpv_t4);
    }
    int16x8_t vmultiplier;
    qcpo_vbslq_s16(&vmultiplier, &vmask, &vpositive_multiplier, &vnegative_multiplier);
    {
      int16x8_t qcpv_t5;
      qcpo_vqrdmulhq_s16(&qcpv_t5, &vacc, &vmultiplier);
      qcp_copy_int16x8_t(&vacc, &qcpv_t5);
    }
    {
      int16x8_t qcpv_t6;
      qcpo_vqaddq_s16(&qcpv_t6, &vacc, &voutput_zero_point);
      qcp_copy_int16x8_t(&vacc, &qcpv_t6);
    }
    int8x8_t vy;
    qcpo_vqmovn_s16(&vy, &vacc);
    if (batch & (4 * sizeof(int8_t))) {
      uint32x2_t qcpv_h3;
      qcpo_vreinterpret_u32_s8(&qcpv_h3, &vy);
      qcpo_vst1_lane_u32((void*) output, &qcpv_h3, 0); output += 4;
      int8x8_t qcpv_dup1;
      qcp_copy_int8x8_t(&qcpv_dup1, &vy);
      {
        int8x8_t qcpv_t7;
        qcpo_vext_s8(&qcpv_t7, &vy, &qcpv_dup1, 4);
        qcp_copy_int8x8_t(&vy, &qcpv_t7);
      }
    }
    if (batch & (2 * sizeof(int8_t))) {
      uint16x4_t qcpv_h4;
      qcpo_vreinterpret_u16_s8(&qcpv_h4, &vy);
      qcpo_vst1_lane_u16((void*) output, &qcpv_h4, 0); output += 2;
      int8x8_t qcpv_dup2;
      qcp_copy_int8x8_t(&qcpv_dup2, &vy);
      {
        int8x8_t qcpv_t8;
        qcpo_vext_s8(&qcpv_t8, &vy, &qcpv_dup2, 2);
        qcp_copy_int8x8_t(&vy, &qcpv_t8);
      }
    }
    if (batch & (1 * sizeof(int8_t))) {
      qcpo_vst1_lane_s8(output, &vy, 0);
    }
  }
}
