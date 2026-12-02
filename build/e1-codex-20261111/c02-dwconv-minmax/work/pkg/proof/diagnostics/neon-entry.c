#include "/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.1/neon/neon_contracts.h"
typedef unsigned long uintptr_t; typedef long intptr_t;
struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
void test_neon(
    size_t channels,
    size_t output_width,
    const float** input,
    const float* weights,
    float* output,
    intptr_t input_stride,
    size_t output_increment,
    size_t input_offset,
    size_t input_pixel_stride,
    const float* zero,
    const struct xnn_f32_minmax_params* restrict params)
/*@ With (lo : fp32) (hi : fp32) Require channels > 0 && output_width > 0 && params != 0 && store(&(params->scalar.min), float, lo) * store(&(params->scalar.max), float, hi) Ensure exists a b, store(&(params@pre->scalar.min), float, a) * store(&(params@pre->scalar.max), float, b) */
{
  qcp_assert(channels != 0);
  qcp_assert(output_width != 0);
  float32x4_t vmax;
  qcpo_vdupq_n_f32(&vmax, params->scalar.max);
  float32x4_t vmin;
  qcpo_vdupq_n_f32(&vmin, params->scalar.min);
  do {
    const float* i0 = input[0];
    qcp_assert(i0 != ((void*)0));
    if (i0 != zero) {
      i0 = (const float*) ((uintptr_t) i0 + input_offset);
    }
    const float* i1 = input[1];
    qcp_assert(i1 != ((void*)0));
    if (i1 != zero) {
      i1 = (const float*) ((uintptr_t) i1 + input_offset);
    }
    const float* i2 = input[2];
    qcp_assert(i2 != ((void*)0));
    if (i2 != zero) {
      i2 = (const float*) ((uintptr_t) i2 + input_offset);
    }
    input = (const float**) ((uintptr_t) input + input_stride);
    size_t c = channels;
    const float* w = weights;
    for (; c >= 4; c -= 4) {
      float32x4_t vacc0123p0;
      qcpo_vld1q_f32(&vacc0123p0, w); w += 4;
      float32x4_t vi0x0123;
      qcpo_vld1q_f32(&vi0x0123, i0); i0 += 4;
      float32x4_t vk0x0123;
      qcpo_vld1q_f32(&vk0x0123, w); w += 4;
      {
        float32x4_t qcpv_t1;
        qcpo_vfmaq_f32(&qcpv_t1, &vacc0123p0, &vi0x0123, &vk0x0123);
        qcp_copy_float32x4_t(&vacc0123p0, &qcpv_t1);
      }
      float32x4_t vi1x0123;
      qcpo_vld1q_f32(&vi1x0123, i1); i1 += 4;
      float32x4_t vk1x0123;
      qcpo_vld1q_f32(&vk1x0123, w); w += 4;
      float32x4_t vacc0123p1;
      qcpo_vmulq_f32(&vacc0123p1, &vi1x0123, &vk1x0123);
      float32x4_t vi2x0123;
      qcpo_vld1q_f32(&vi2x0123, i2); i2 += 4;
      float32x4_t vk2x0123;
      qcpo_vld1q_f32(&vk2x0123, w); w += 4;
      {
        float32x4_t qcpv_t2;
        qcpo_vfmaq_f32(&qcpv_t2, &vacc0123p0, &vi2x0123, &vk2x0123);
        qcp_copy_float32x4_t(&vacc0123p0, &qcpv_t2);
      }
      // Add up all accumulators to vacc0123p0
      {
        float32x4_t qcpv_t3;
        qcpo_vaddq_f32(&qcpv_t3, &vacc0123p0, &vacc0123p1);
        qcp_copy_float32x4_t(&vacc0123p0, &qcpv_t3);
      }
      float32x4_t vacc0123;
      qcpo_vmaxq_f32(&vacc0123, &vacc0123p0, &vmin);
      {
        float32x4_t qcpv_t4;
        qcpo_vminq_f32(&qcpv_t4, &vacc0123, &vmax);
        qcp_copy_float32x4_t(&vacc0123, &qcpv_t4);
      }
      qcpo_vst1q_f32(output, &vacc0123); output += 4;
    }
    if (c != 0) {
      float32x4_t vacc0123p0;
      qcpo_vld1q_f32(&vacc0123p0, w); w += 4;
      float32x4_t vi0x0123;
      qcpo_vld1q_f32(&vi0x0123, i0);
      float32x4_t vk0x0123;
      qcpo_vld1q_f32(&vk0x0123, w); w += 4;
      {
        float32x4_t qcpv_t5;
        qcpo_vfmaq_f32(&qcpv_t5, &vacc0123p0, &vi0x0123, &vk0x0123);
        qcp_copy_float32x4_t(&vacc0123p0, &qcpv_t5);
      }
      float32x4_t vi1x0123;
      qcpo_vld1q_f32(&vi1x0123, i1);
      float32x4_t vk1x0123;
      qcpo_vld1q_f32(&vk1x0123, w); w += 4;
      float32x4_t vacc0123p1;
      qcpo_vmulq_f32(&vacc0123p1, &vi1x0123, &vk1x0123);
      float32x4_t vi2x0123;
      qcpo_vld1q_f32(&vi2x0123, i2);
      float32x4_t vk2x0123;
      qcpo_vld1q_f32(&vk2x0123, w); w += 4;
      {
        float32x4_t qcpv_t6;
        qcpo_vfmaq_f32(&qcpv_t6, &vacc0123p0, &vi2x0123, &vk2x0123);
        qcp_copy_float32x4_t(&vacc0123p0, &qcpv_t6);
      }
      // Add up all accumulators to vacc0123p0
      {
        float32x4_t qcpv_t7;
        qcpo_vaddq_f32(&qcpv_t7, &vacc0123p0, &vacc0123p1);
        qcp_copy_float32x4_t(&vacc0123p0, &qcpv_t7);
      }
      float32x4_t vacc0123;
      qcpo_vmaxq_f32(&vacc0123, &vacc0123p0, &vmin);
      {
        float32x4_t qcpv_t8;
        qcpo_vminq_f32(&qcpv_t8, &vacc0123, &vmax);
        qcp_copy_float32x4_t(&vacc0123, &qcpv_t8);
      }
      float32x2_t vacc01;
      qcpo_vget_low_f32(&vacc01, &vacc0123);
      if (c & 2) {
        qcpo_vst1_f32(output, &vacc01); output += 2;
        qcpo_vget_high_f32(&vacc01, &vacc0123);
      }
      if (c & 1) {
        qcpo_vst1_lane_f32(output, &vacc01, 0); output += 1;
      }
    }
    input_offset += input_pixel_stride;
    output = (float*) ((uintptr_t) output + output_increment);
    output_width -= 1;  /* R15: moved from the do-while condition */
  } while (output_width != 0);
}
