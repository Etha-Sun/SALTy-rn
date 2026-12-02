#include "/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.1/neon/neon_contracts.h"
#include "/srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c02-dwconv-minmax/work/pkg/contracts/model/memory.h"
typedef unsigned long long uintptr_t; typedef long long intptr_t;
struct xnn_f32_minmax_params { struct {float min;float max;} scalar; };
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
/*@ Import Coq Require Import DwconvNeon.Registers */
/* [VEKTO-C-018] Read-only memory and output are separated in Require; no in-place calls. */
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
/*@ With (D:Geometry) (F:DwROMap) (P:DwPtrMap) (W:list Z) (O:DwOutput) (lo:fp32) (hi:fp32)
 Require params!=0 && channels>0 && output_width>0 && channels==dw_channels(D) && output_width==dw_width(D) && input==dw_input(D) && weights==dw_weights(D) && output==dw_out(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_offset==dw_offset(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && dw_valid(F,P,W,D) && dw_distinct(W) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && dw_data(F) * dw_ptr_data(P) * dw_output(W,O)
 Ensure exists O2, dw_result_related(W,D,O,dw_A_result(F,P,D,lo,hi,O),O2) && dw_data(F) * dw_ptr_data(P) * dw_output(W,O2) */
{
  qcp_assert(channels != 0);
  qcp_assert(output_width != 0);
  float32x4_t vmax;
  qcpo_vdupq_n_f32(&vmax, params->scalar.max);
  float32x4_t vmin;
  qcpo_vdupq_n_f32(&vmin, params->scalar.min);
  do {
/*@ Assert exists ST, channels==dw_channels(D) && weights==dw_weights(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && params==params@pre && params!=0 && channels>0 && dw_width(D)>0 && dw_valid(F,P,W,D) && dw_distinct(W) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && 0<=output_width && output_width<=dw_width(D) && input==dw_table(D,(dw_width(D)-output_width)) && input_offset==dw_offset_at(D,(dw_width(D)-output_width)) && output==dw_output_at(D,(dw_width(D)-output_width)) && 0<output_width && dw_ptr_present(P,pointer_offset(input,0,float*)) && dw_ptr_present(P,pointer_offset(input,1,float*)) && dw_ptr_present(P,pointer_offset(input,2,float*)) && dw_ptr_get(P,pointer_offset(input,0,float*))!=0 && dw_ptr_get(P,pointer_offset(input,1,float*))!=0 && dw_ptr_get(P,pointer_offset(input,2,float*))!=0 && dw_result_related(W,D,O,dw_A_progress(F,P,D,(dw_width(D)-output_width),0,lo,hi,O),ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) * UIntArray::full(vmax.s,4,n_vdupq_n_f32(hi)) * UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo)) */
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
/*@ Inv Assert exists ST, channels==dw_channels(D) && weights==dw_weights(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && params==params@pre && params!=0 && channels>0 && dw_width(D)>0 && dw_valid(F,P,W,D) && dw_distinct(W) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && 0<output_width && output_width<=dw_width(D) && input==dw_table(D,(dw_width(D)-output_width)+1) && input_offset==dw_offset_at(D,(dw_width(D)-output_width)) && 0<=c && c<=channels && (channels-c)%4==0 && output==dw_output_at(D,(dw_width(D)-output_width))+4*(channels-c) && w==pointer_offset(weights,4*(channels-c),float) && i0==dw_input_row(P,D,(dw_width(D)-output_width),0)+4*(channels-c) && i1==dw_input_row(P,D,(dw_width(D)-output_width),1)+4*(channels-c) && i2==dw_input_row(P,D,(dw_width(D)-output_width),2)+4*(channels-c) && dw_result_related(W,D,O,dw_A_progress(F,P,D,(dw_width(D)-output_width),(channels-c),lo,hi,O),ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) * UIntArray::full(vmax.s,4,n_vdupq_n_f32(hi)) * UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo)) */
    for (; c >= 4; c -= 4) {
/*@ Assert exists ST, channels==dw_channels(D) && weights==dw_weights(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && params==params@pre && params!=0 && channels>0 && dw_width(D)>0 && dw_valid(F,P,W,D) && dw_distinct(W) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && 0<output_width && output_width<=dw_width(D) && input==dw_table(D,(dw_width(D)-output_width)+1) && input_offset==dw_offset_at(D,(dw_width(D)-output_width)) && 0<=c && c<=channels && (channels-c)%4==0 && output==dw_output_at(D,(dw_width(D)-output_width))+4*(channels-c) && w==pointer_offset(weights,4*(channels-c),float) && i0==dw_input_row(P,D,(dw_width(D)-output_width),0)+4*(channels-c) && i1==dw_input_row(P,D,(dw_width(D)-output_width),1)+4*(channels-c) && i2==dw_input_row(P,D,(dw_width(D)-output_width),2)+4*(channels-c) && c>=4 && dw_write_window(W,output,4) && dw_window(F,w,4) && dw_window(F,i0,4) && dw_window(F,i1,4) && dw_window(F,i2,4) && dw_window(F,pointer_offset(w,0,float),4) && dw_window(F,pointer_offset(w,4,float),4) && dw_window(F,pointer_offset(w,8,float),4) && dw_window(F,pointer_offset(w,12,float),4) && dw_result_related(W,D,O,dw_A_progress(F,P,D,(dw_width(D)-output_width),(channels-c),lo,hi,O),ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) * UIntArray::full(vmax.s,4,n_vdupq_n_f32(hi)) * UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo)) */
      float32x4_t vacc0123p0;
      qcpo_vld1q_f32(&vacc0123p0, w) /*@ where base=w, n=4, idx=0, L=dw_span(F,w,4) */; w += 4;
      float32x4_t vi0x0123;
      qcpo_vld1q_f32(&vi0x0123, i0) /*@ where base=i0, n=4, idx=0, L=dw_span(F,i0,4) */; i0 += 4;
      float32x4_t vk0x0123;
      qcpo_vld1q_f32(&vk0x0123, w) /*@ where base=w, n=4, idx=0, L=dw_span(F,w,4) */; w += 4;
      {
        float32x4_t qcpv_t1;
        qcpo_vfmaq_f32(&qcpv_t1, &vacc0123p0, &vi0x0123, &vk0x0123);
        qcp_copy_float32x4_t(&vacc0123p0, &qcpv_t1);
      }
      float32x4_t vi1x0123;
      qcpo_vld1q_f32(&vi1x0123, i1) /*@ where base=i1, n=4, idx=0, L=dw_span(F,i1,4) */; i1 += 4;
      float32x4_t vk1x0123;
      qcpo_vld1q_f32(&vk1x0123, w) /*@ where base=w, n=4, idx=0, L=dw_span(F,w,4) */; w += 4;
      float32x4_t vacc0123p1;
      qcpo_vmulq_f32(&vacc0123p1, &vi1x0123, &vk1x0123);
      float32x4_t vi2x0123;
      qcpo_vld1q_f32(&vi2x0123, i2) /*@ where base=i2, n=4, idx=0, L=dw_span(F,i2,4) */; i2 += 4;
      float32x4_t vk2x0123;
      qcpo_vld1q_f32(&vk2x0123, w) /*@ where base=w, n=4, idx=0, L=dw_span(F,w,4) */; w += 4;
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
      qcpo_vst1q_f32(output, &vacc0123) /*@ where m=4 */; output += 4;
    }
    if (c != 0) {
/*@ Assert exists ST, (channels==dw_channels(D) && weights==dw_weights(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && params==params@pre && params!=0 && channels>0 && dw_width(D)>0 && dw_valid(F,P,W,D) && dw_distinct(W) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && 0<output_width && output_width<=dw_width(D) && input==dw_table(D,(dw_width(D)-output_width)+1) && input_offset==dw_offset_at(D,(dw_width(D)-output_width)) && 0<=c && c<=channels && (channels-c)%4==0 && output==dw_output_at(D,(dw_width(D)-output_width))+4*(channels-c) && w==pointer_offset(weights,4*(channels-c),float) && i0==dw_input_row(P,D,(dw_width(D)-output_width),0)+4*(channels-c) && i1==dw_input_row(P,D,(dw_width(D)-output_width),1)+4*(channels-c) && i2==dw_input_row(P,D,(dw_width(D)-output_width),2)+4*(channels-c) && dw_window(F,w,4) && dw_window(F,i0,4) && dw_window(F,i1,4) && dw_window(F,i2,4) && dw_window(F,pointer_offset(w,0,float),4) && dw_window(F,pointer_offset(w,4,float),4) && dw_window(F,pointer_offset(w,8,float),4) && dw_window(F,pointer_offset(w,12,float),4) && c==1 && dw_write_window(W,output,1) && dw_result_related(W,D,O,dw_A_progress(F,P,D,(dw_width(D)-output_width),(channels-c),lo,hi,O),ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) * UIntArray::full(vmax.s,4,n_vdupq_n_f32(hi)) * UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo))) || (channels==dw_channels(D) && weights==dw_weights(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && params==params@pre && params!=0 && channels>0 && dw_width(D)>0 && dw_valid(F,P,W,D) && dw_distinct(W) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && 0<output_width && output_width<=dw_width(D) && input==dw_table(D,(dw_width(D)-output_width)+1) && input_offset==dw_offset_at(D,(dw_width(D)-output_width)) && 0<=c && c<=channels && (channels-c)%4==0 && output==dw_output_at(D,(dw_width(D)-output_width))+4*(channels-c) && w==pointer_offset(weights,4*(channels-c),float) && i0==dw_input_row(P,D,(dw_width(D)-output_width),0)+4*(channels-c) && i1==dw_input_row(P,D,(dw_width(D)-output_width),1)+4*(channels-c) && i2==dw_input_row(P,D,(dw_width(D)-output_width),2)+4*(channels-c) && dw_window(F,w,4) && dw_window(F,i0,4) && dw_window(F,i1,4) && dw_window(F,i2,4) && dw_window(F,pointer_offset(w,0,float),4) && dw_window(F,pointer_offset(w,4,float),4) && dw_window(F,pointer_offset(w,8,float),4) && dw_window(F,pointer_offset(w,12,float),4) && c==2 && dw_write_window(W,output,1) && dw_write_window(W,output,2) && dw_result_related(W,D,O,dw_A_progress(F,P,D,(dw_width(D)-output_width),(channels-c),lo,hi,O),ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) * UIntArray::full(vmax.s,4,n_vdupq_n_f32(hi)) * UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo))) || (channels==dw_channels(D) && weights==dw_weights(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && params==params@pre && params!=0 && channels>0 && dw_width(D)>0 && dw_valid(F,P,W,D) && dw_distinct(W) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && 0<output_width && output_width<=dw_width(D) && input==dw_table(D,(dw_width(D)-output_width)+1) && input_offset==dw_offset_at(D,(dw_width(D)-output_width)) && 0<=c && c<=channels && (channels-c)%4==0 && output==dw_output_at(D,(dw_width(D)-output_width))+4*(channels-c) && w==pointer_offset(weights,4*(channels-c),float) && i0==dw_input_row(P,D,(dw_width(D)-output_width),0)+4*(channels-c) && i1==dw_input_row(P,D,(dw_width(D)-output_width),1)+4*(channels-c) && i2==dw_input_row(P,D,(dw_width(D)-output_width),2)+4*(channels-c) && dw_window(F,w,4) && dw_window(F,i0,4) && dw_window(F,i1,4) && dw_window(F,i2,4) && dw_window(F,pointer_offset(w,0,float),4) && dw_window(F,pointer_offset(w,4,float),4) && dw_window(F,pointer_offset(w,8,float),4) && dw_window(F,pointer_offset(w,12,float),4) && c==3 && dw_write_window(W,output,1) && dw_write_window(W,output,2) && dw_write_window(W,pointer_offset(output,2,float),1) && dw_result_related(W,D,O,dw_A_progress(F,P,D,(dw_width(D)-output_width),(channels-c),lo,hi,O),ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) * UIntArray::full(vmax.s,4,n_vdupq_n_f32(hi)) * UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo))) */
      float32x4_t vacc0123p0;
      qcpo_vld1q_f32(&vacc0123p0, w) /*@ where base=w, n=4, idx=0, L=dw_span(F,w,4) */; w += 4;
      float32x4_t vi0x0123;
      qcpo_vld1q_f32(&vi0x0123, i0) /*@ where base=i0, n=4, idx=0, L=dw_span(F,i0,4) */;
      float32x4_t vk0x0123;
      qcpo_vld1q_f32(&vk0x0123, w) /*@ where base=w, n=4, idx=0, L=dw_span(F,w,4) */; w += 4;
      {
        float32x4_t qcpv_t5;
        qcpo_vfmaq_f32(&qcpv_t5, &vacc0123p0, &vi0x0123, &vk0x0123);
        qcp_copy_float32x4_t(&vacc0123p0, &qcpv_t5);
      }
      float32x4_t vi1x0123;
      qcpo_vld1q_f32(&vi1x0123, i1) /*@ where base=i1, n=4, idx=0, L=dw_span(F,i1,4) */;
      float32x4_t vk1x0123;
      qcpo_vld1q_f32(&vk1x0123, w) /*@ where base=w, n=4, idx=0, L=dw_span(F,w,4) */; w += 4;
      float32x4_t vacc0123p1;
      qcpo_vmulq_f32(&vacc0123p1, &vi1x0123, &vk1x0123);
      float32x4_t vi2x0123;
      qcpo_vld1q_f32(&vi2x0123, i2) /*@ where base=i2, n=4, idx=0, L=dw_span(F,i2,4) */;
      float32x4_t vk2x0123;
      qcpo_vld1q_f32(&vk2x0123, w) /*@ where base=w, n=4, idx=0, L=dw_span(F,w,4) */; w += 4;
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
        qcpo_vst1_f32(output, &vacc01) /*@ where m=2 */; output += 2;
        qcpo_vget_high_f32(&vacc01, &vacc0123);
      }
      if (c & 1) {
        qcpo_vst1_lane_f32(output, &vacc01, 0) /*@ where m=1 */; output += 1;
      }
    }
    input_offset += input_pixel_stride;
    output = (float*) ((uintptr_t) output + output_increment);
    output_width -= 1;  /* R15: moved from the do-while condition */
  } /*@ Inv Assert exists ST, channels==dw_channels(D) && weights==dw_weights(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && params==params@pre && params!=0 && channels>0 && dw_width(D)>0 && dw_valid(F,P,W,D) && dw_distinct(W) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && 0<=output_width && output_width<=dw_width(D) && input==dw_table(D,(dw_width(D)-output_width)) && input_offset==dw_offset_at(D,(dw_width(D)-output_width)) && output==dw_output_at(D,(dw_width(D)-output_width)) && dw_result_related(W,D,O,dw_A_progress(F,P,D,(dw_width(D)-output_width),0,lo,hi,O),ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) * UIntArray::full(vmax.s,4,n_vdupq_n_f32(hi)) * UIntArray::full(vmin.s,4,n_vdupq_n_f32(lo)) */ while (output_width != 0);
}
