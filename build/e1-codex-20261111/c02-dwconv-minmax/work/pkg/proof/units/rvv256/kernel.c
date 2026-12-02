#include "/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.1/rvv/rvv_contracts_vlen256.h"
#include "/srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c02-dwconv-minmax/work/pkg/contracts/model/memory.h"
typedef unsigned long long uintptr_t; typedef long long intptr_t;
struct xnn_f32_minmax_params { struct {float min;float max;} scalar; };
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
#define assert(c) qcp_assert(c)
#define XNN_OOB_READS
#define XNN_UNPREDICTABLE(x) (x)
/*@ Import Coq Require Import DwconvRvv256.Registers */
/* [VEKTO-C-018] Read-only memory and output are separated in Require; no in-place calls. */
void test_rvv(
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
    const struct xnn_f32_minmax_params* restrict params) XNN_OOB_READS
/*@ With (D:Geometry) (F:DwROMap) (P:DwPtrMap) (W:list Z) (O:DwOutput) (lo:fp32) (hi:fp32) (vf:Z->Z)
 Require params!=0 && channels>0 && output_width>0 && channels==dw_channels(D) && output_width==dw_width(D) && input==dw_input(D) && weights==dw_weights(D) && output==dw_out(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_offset==dw_offset(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && dw_valid(F,P,W,D) && dw_distinct(W) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && vsl_ok(32,vf) && dw_data(F) * dw_ptr_data(P) * dw_output(W,O)
 Ensure exists O2, dw_result_related(W,D,O,dw_B_result(vf,F,P,D,lo,hi,O),O2) && dw_data(F) * dw_ptr_data(P) * dw_output(W,O2) */
{
  assert(channels != 0);
  assert(output_width != 0);

  // Hoist scalar min/max parameters to reduce scalar memory accesses in the loop
  const float v_min = params->scalar.min;
  const float v_max = params->scalar.max;

  size_t c_rem = channels;
  const float* w = weights;
  size_t channel_idx = 0;

  // Outer loop: Strip-mine the channels (C-dimension)
/*@ Inv Assert exists ST, channels==dw_channels(D) && output_width==dw_width(D) && input==dw_input(D) && weights==dw_weights(D) && output==dw_out(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_offset==dw_offset(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && params==params@pre && params!=0 && channels>0 && output_width>0 && dw_valid(F,P,W,D) && dw_distinct(W) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(v_min,lo) && dw_same(v_max,hi) && vsl_ok(32,vf) && 0<=c_rem && c_rem<=channels && channel_idx==channels-c_rem && dw_B_cursor(vf,channels,channel_idx) && dw_ptr_present(P,pointer_offset(input,0,float*)) && dw_ptr_present(P,pointer_offset(input,1,float*)) && dw_ptr_present(P,pointer_offset(input,2,float*)) && dw_ptr_get(P,pointer_offset(input,0,float*))!=0 && dw_ptr_get(P,pointer_offset(input,1,float*))!=0 && dw_ptr_get(P,pointer_offset(input,2,float*))!=0 && w==pointer_offset(weights,4*channel_idx,float) && dw_result_related(W,D,O,dw_B_progress(vf,F,P,D,channel_idx,lo,hi,O),ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) */
  while (c_rem > 0) {
    const size_t vl = __riscv_vsetvl_e32m4(c_rem) /*@ where vf=vf */;
/*@ Assert exists ST, channels==dw_channels(D) && output_width==dw_width(D) && input==dw_input(D) && weights==dw_weights(D) && output==dw_out(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_offset==dw_offset(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && params==params@pre && params!=0 && channels>0 && output_width>0 && dw_valid(F,P,W,D) && dw_distinct(W) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(v_min,lo) && dw_same(v_max,hi) && vsl_ok(32,vf) && 0<=c_rem && c_rem<=channels && channel_idx==channels-c_rem && dw_B_cursor(vf,channels,channel_idx) && dw_ptr_present(P,pointer_offset(input,0,float*)) && dw_ptr_present(P,pointer_offset(input,1,float*)) && dw_ptr_present(P,pointer_offset(input,2,float*)) && dw_ptr_get(P,pointer_offset(input,0,float*))!=0 && dw_ptr_get(P,pointer_offset(input,1,float*))!=0 && dw_ptr_get(P,pointer_offset(input,2,float*))!=0 && c_rem>0 && vl==vsl_app(vf,c_rem) && 1<=vl && vl<=c_rem && vl<=32 && w==pointer_offset(weights,4*channel_idx,float) && dw_window(F,w,vl) && dw_window(F,pointer_offset(w,vl,float),vl) && dw_window(F,pointer_offset(w,vl+vl,float),vl) && dw_window(F,pointer_offset(w,(vl+vl)+vl,float),vl) && dw_window(F,pointer_offset(w,1*vl,float),vl) && dw_window(F,pointer_offset(w,2*vl,float),vl) && dw_window(F,pointer_offset(w,3*vl,float),vl) && dw_result_related(W,D,O,dw_B_progress(vf,F,P,D,channel_idx,lo,hi,O),ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) */

    // Hoist weight loads: weights are stored in blocks of 'vl' for each kernel parameter.
    // Saturn's VLS handles these unit-stride loads efficiently.
    vfloat32m4_t vb;
    qcp_p_vle32_v_f32m4(&vb, w, vl) /*@ where b=w, n=vl, L=dw_span(F,w,vl) */; w += vl;
    vfloat32m4_t vk0;
    qcp_p_vle32_v_f32m4(&vk0, w, vl) /*@ where b=w, n=vl, L=dw_span(F,w,vl) */; w += vl;
    vfloat32m4_t vk1;
    qcp_p_vle32_v_f32m4(&vk1, w, vl) /*@ where b=w, n=vl, L=dw_span(F,w,vl) */; w += vl;
    vfloat32m4_t vk2;
    qcp_p_vle32_v_f32m4(&vk2, w, vl) /*@ where b=w, n=vl, L=dw_span(F,w,vl) */; w += vl;

    const float** current_input = input;
    size_t current_input_offset = input_offset;
    uintptr_t current_output = (uintptr_t)output + (channel_idx * sizeof(float));
    const size_t output_step = (channels * sizeof(float)) + output_increment;

    // Pre-load the first pixel's vector inputs to initialize the software pipeline.
    const float* i0 = current_input[0];
    const float* i1 = current_input[1];
    const float* i2 = current_input[2];
    if XNN_UNPREDICTABLE(i0 != zero) i0 = (const float*)((uintptr_t)i0 + current_input_offset);
    if XNN_UNPREDICTABLE(i1 != zero) i1 = (const float*)((uintptr_t)i1 + current_input_offset);
    if XNN_UNPREDICTABLE(i2 != zero) i2 = (const float*)((uintptr_t)i2 + current_input_offset);

/*@ Assert exists ST T0 T1 T2 T3, channels==dw_channels(D) && output_width==dw_width(D) && input==dw_input(D) && weights==dw_weights(D) && output==dw_out(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_offset==dw_offset(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && params==params@pre && params!=0 && channels>0 && output_width>0 && dw_valid(F,P,W,D) && dw_distinct(W) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(v_min,lo) && dw_same(v_max,hi) && vsl_ok(32,vf) && 0<=c_rem && c_rem<=channels && channel_idx==channels-c_rem && dw_B_cursor(vf,channels,channel_idx) && dw_ptr_present(P,pointer_offset(input,0,float*)) && dw_ptr_present(P,pointer_offset(input,1,float*)) && dw_ptr_present(P,pointer_offset(input,2,float*)) && dw_ptr_get(P,pointer_offset(input,0,float*))!=0 && dw_ptr_get(P,pointer_offset(input,1,float*))!=0 && dw_ptr_get(P,pointer_offset(input,2,float*))!=0 && c_rem>0 && vl==vsl_app(vf,c_rem) && 1<=vl && vl<=c_rem && vl<=32 && w==pointer_offset(weights,4*channel_idx+4*vl,float) && output_step==word64(channels*sizeof(float)+output_increment) && i0==dw_input_row(P,D,0,0) && i1==dw_input_row(P,D,0,1) && i2==dw_input_row(P,D,0,2) && current_input==dw_table(D,0) && current_input_offset==dw_offset_at(D,0) && current_output==dw_output_at(D,0)+4*channel_idx && dw_write_window(W,(float*)current_output,vl) && dw_window(F,i0+channel_idx,vl) && dw_window(F,i1+channel_idx,vl) && dw_window(F,i2+channel_idx,vl) && Zlength(T0)==32-vl && Zlength(T1)==32-vl && Zlength(T2)==32-vl && Zlength(T3)==32-vl && dw_result_related(W,D,O,dw_B_progress(vf,F,P,D,channel_idx,lo,hi,O),ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) * UIntArray::full(vb.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+0*vl,float),vl),T0)) * UIntArray::full(vk0.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+1*vl,float),vl),T1)) * UIntArray::full(vk1.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+2*vl,float),vl),T2)) * UIntArray::full(vk2.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+3*vl,float),vl),T3)) */
    vfloat32m4_t vi0;
    qcp_p_vle32_v_f32m4(&vi0, i0 + channel_idx, vl) /*@ where b=i0 + channel_idx, n=vl, L=dw_span(F,i0 + channel_idx,vl) */;
    vfloat32m4_t vi1;
    qcp_p_vle32_v_f32m4(&vi1, i1 + channel_idx, vl) /*@ where b=i1 + channel_idx, n=vl, L=dw_span(F,i1 + channel_idx,vl) */;
    vfloat32m4_t vi2;
    qcp_p_vle32_v_f32m4(&vi2, i2 + channel_idx, vl) /*@ where b=i2 + channel_idx, n=vl, L=dw_span(F,i2 + channel_idx,vl) */;

    size_t ow = 0;
    // Software Pipelined Loop: Overlap arithmetic of current pixel with loads of next pixel.
    // LMUL=4 provides a long chime (8+ cycles depending on DLEN) to hide FMA latency.
    if (output_width > 1) {
/*@ Inv Assert exists ST T0 T1 T2 T3 T4 T5 T6, channels==dw_channels(D) && output_width==dw_width(D) && input==dw_input(D) && weights==dw_weights(D) && output==dw_out(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_offset==dw_offset(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && params==params@pre && params!=0 && channels>0 && output_width>0 && dw_valid(F,P,W,D) && dw_distinct(W) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(v_min,lo) && dw_same(v_max,hi) && vsl_ok(32,vf) && 0<=c_rem && c_rem<=channels && channel_idx==channels-c_rem && dw_B_cursor(vf,channels,channel_idx) && dw_ptr_present(P,pointer_offset(input,0,float*)) && dw_ptr_present(P,pointer_offset(input,1,float*)) && dw_ptr_present(P,pointer_offset(input,2,float*)) && dw_ptr_get(P,pointer_offset(input,0,float*))!=0 && dw_ptr_get(P,pointer_offset(input,1,float*))!=0 && dw_ptr_get(P,pointer_offset(input,2,float*))!=0 && c_rem>0 && vl==vsl_app(vf,c_rem) && 1<=vl && vl<=c_rem && vl<=32 && w==pointer_offset(weights,4*channel_idx+4*vl,float) && output_step==word64(channels*sizeof(float)+output_increment) && i0==dw_input_row(P,D,0,0) && i1==dw_input_row(P,D,0,1) && i2==dw_input_row(P,D,0,2) && current_input==dw_table(D,ow) && current_input_offset==dw_offset_at(D,ow) && current_output==dw_output_at(D,ow)+4*channel_idx && dw_write_window(W,(float*)current_output,vl) && 0<=ow && ow<=output_width-1 && output_width>1 && Zlength(T0)==32-vl && Zlength(T1)==32-vl && Zlength(T2)==32-vl && Zlength(T3)==32-vl && Zlength(T4)==32-vl && Zlength(T5)==32-vl && Zlength(T6)==32-vl && dw_result_related(W,D,O,dw_B_inner_progress(vf,F,P,D,channel_idx,vl,ow,lo,hi,O),ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) * UIntArray::full(vb.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+0*vl,float),vl),T0)) * UIntArray::full(vk0.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+1*vl,float),vl),T1)) * UIntArray::full(vk1.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+2*vl,float),vl),T2)) * UIntArray::full(vk2.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+3*vl,float),vl),T3)) * UIntArray::full(vi0.s,32,app(dw_vload(F,pointer_offset(dw_input_row(P,D,ow,0),channel_idx,float),vl),T4)) * UIntArray::full(vi1.s,32,app(dw_vload(F,pointer_offset(dw_input_row(P,D,ow,1),channel_idx,float),vl),T5)) * UIntArray::full(vi2.s,32,app(dw_vload(F,pointer_offset(dw_input_row(P,D,ow,2),channel_idx,float),vl),T6)) */
      for (; ow < output_width - 1; ow++) {
        // Resolve pointers for the NEXT pixel ahead of time.
        const float** next_input = (const float**) ((uintptr_t) current_input + input_stride);
        size_t next_input_offset = current_input_offset + input_pixel_stride;
/*@ Assert exists ST T0 T1 T2 T3 T4 T5 T6, channels==dw_channels(D) && output_width==dw_width(D) && input==dw_input(D) && weights==dw_weights(D) && output==dw_out(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_offset==dw_offset(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && params==params@pre && params!=0 && channels>0 && output_width>0 && dw_valid(F,P,W,D) && dw_distinct(W) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(v_min,lo) && dw_same(v_max,hi) && vsl_ok(32,vf) && 0<=c_rem && c_rem<=channels && channel_idx==channels-c_rem && dw_B_cursor(vf,channels,channel_idx) && dw_ptr_present(P,pointer_offset(input,0,float*)) && dw_ptr_present(P,pointer_offset(input,1,float*)) && dw_ptr_present(P,pointer_offset(input,2,float*)) && dw_ptr_get(P,pointer_offset(input,0,float*))!=0 && dw_ptr_get(P,pointer_offset(input,1,float*))!=0 && dw_ptr_get(P,pointer_offset(input,2,float*))!=0 && c_rem>0 && vl==vsl_app(vf,c_rem) && 1<=vl && vl<=c_rem && vl<=32 && w==pointer_offset(weights,4*channel_idx+4*vl,float) && output_step==word64(channels*sizeof(float)+output_increment) && i0==dw_input_row(P,D,0,0) && i1==dw_input_row(P,D,0,1) && i2==dw_input_row(P,D,0,2) && current_input==dw_table(D,ow) && current_input_offset==dw_offset_at(D,ow) && current_output==dw_output_at(D,ow)+4*channel_idx && dw_write_window(W,(float*)current_output,vl) && 0<=ow && ow<=output_width-1 && output_width>1 && Zlength(T0)==32-vl && Zlength(T1)==32-vl && Zlength(T2)==32-vl && Zlength(T3)==32-vl && Zlength(T4)==32-vl && Zlength(T5)==32-vl && Zlength(T6)==32-vl && ow<output_width-1 && next_input==dw_table(D,ow+1) && next_input_offset==dw_offset_at(D,ow+1) && dw_ptr_present(P,pointer_offset(next_input,0,float*)) && dw_ptr_present(P,pointer_offset(next_input,1,float*)) && dw_ptr_present(P,pointer_offset(next_input,2,float*)) && dw_ptr_get(P,pointer_offset(next_input,0,float*))!=0 && dw_ptr_get(P,pointer_offset(next_input,1,float*))!=0 && dw_ptr_get(P,pointer_offset(next_input,2,float*))!=0 && dw_result_related(W,D,O,dw_B_inner_progress(vf,F,P,D,channel_idx,vl,ow,lo,hi,O),ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) * UIntArray::full(vb.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+0*vl,float),vl),T0)) * UIntArray::full(vk0.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+1*vl,float),vl),T1)) * UIntArray::full(vk1.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+2*vl,float),vl),T2)) * UIntArray::full(vk2.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+3*vl,float),vl),T3)) * UIntArray::full(vi0.s,32,app(dw_vload(F,pointer_offset(dw_input_row(P,D,ow,0),channel_idx,float),vl),T4)) * UIntArray::full(vi1.s,32,app(dw_vload(F,pointer_offset(dw_input_row(P,D,ow,1),channel_idx,float),vl),T5)) * UIntArray::full(vi2.s,32,app(dw_vload(F,pointer_offset(dw_input_row(P,D,ow,2),channel_idx,float),vl),T6)) */

        const float* ni0 = next_input[0];
        const float* ni1 = next_input[1];
        const float* ni2 = next_input[2];
        if XNN_UNPREDICTABLE(ni0 != zero) ni0 = (const float*)((uintptr_t)ni0 + next_input_offset);
        if XNN_UNPREDICTABLE(ni1 != zero) ni1 = (const float*)((uintptr_t)ni1 + next_input_offset);
        if XNN_UNPREDICTABLE(ni2 != zero) ni2 = (const float*)((uintptr_t)ni2 + next_input_offset);

        // Interleaving strategy: Once an input is read by the VXS (arithmetic),
        // we immediately issue a VLS (load) to the same register group for the next pixel.
/*@ Assert exists ST T0 T1 T2 T3 T4 T5 T6, channels==dw_channels(D) && output_width==dw_width(D) && input==dw_input(D) && weights==dw_weights(D) && output==dw_out(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_offset==dw_offset(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && params==params@pre && params!=0 && channels>0 && output_width>0 && dw_valid(F,P,W,D) && dw_distinct(W) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(v_min,lo) && dw_same(v_max,hi) && vsl_ok(32,vf) && 0<=c_rem && c_rem<=channels && channel_idx==channels-c_rem && dw_B_cursor(vf,channels,channel_idx) && dw_ptr_present(P,pointer_offset(input,0,float*)) && dw_ptr_present(P,pointer_offset(input,1,float*)) && dw_ptr_present(P,pointer_offset(input,2,float*)) && dw_ptr_get(P,pointer_offset(input,0,float*))!=0 && dw_ptr_get(P,pointer_offset(input,1,float*))!=0 && dw_ptr_get(P,pointer_offset(input,2,float*))!=0 && c_rem>0 && vl==vsl_app(vf,c_rem) && 1<=vl && vl<=c_rem && vl<=32 && w==pointer_offset(weights,4*channel_idx+4*vl,float) && output_step==word64(channels*sizeof(float)+output_increment) && i0==dw_input_row(P,D,0,0) && i1==dw_input_row(P,D,0,1) && i2==dw_input_row(P,D,0,2) && current_input==dw_table(D,ow) && current_input_offset==dw_offset_at(D,ow) && current_output==dw_output_at(D,ow)+4*channel_idx && dw_write_window(W,(float*)current_output,vl) && 0<=ow && ow<=output_width-1 && output_width>1 && Zlength(T0)==32-vl && Zlength(T1)==32-vl && Zlength(T2)==32-vl && Zlength(T3)==32-vl && Zlength(T4)==32-vl && Zlength(T5)==32-vl && Zlength(T6)==32-vl && ow<output_width-1 && next_input==dw_table(D,ow+1) && next_input_offset==dw_offset_at(D,ow+1) && dw_ptr_present(P,pointer_offset(next_input,0,float*)) && dw_ptr_present(P,pointer_offset(next_input,1,float*)) && dw_ptr_present(P,pointer_offset(next_input,2,float*)) && dw_ptr_get(P,pointer_offset(next_input,0,float*))!=0 && dw_ptr_get(P,pointer_offset(next_input,1,float*))!=0 && dw_ptr_get(P,pointer_offset(next_input,2,float*))!=0 && ni0==dw_input_row(P,D,ow+1,0) && ni1==dw_input_row(P,D,ow+1,1) && ni2==dw_input_row(P,D,ow+1,2) && dw_window(F,ni0+channel_idx,vl) && dw_window(F,ni1+channel_idx,vl) && dw_window(F,ni2+channel_idx,vl) && dw_result_related(W,D,O,dw_B_inner_progress(vf,F,P,D,channel_idx,vl,ow,lo,hi,O),ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) * UIntArray::full(vb.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+0*vl,float),vl),T0)) * UIntArray::full(vk0.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+1*vl,float),vl),T1)) * UIntArray::full(vk1.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+2*vl,float),vl),T2)) * UIntArray::full(vk2.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+3*vl,float),vl),T3)) * UIntArray::full(vi0.s,32,app(dw_vload(F,pointer_offset(dw_input_row(P,D,ow,0),channel_idx,float),vl),T4)) * UIntArray::full(vi1.s,32,app(dw_vload(F,pointer_offset(dw_input_row(P,D,ow,1),channel_idx,float),vl),T5)) * UIntArray::full(vi2.s,32,app(dw_vload(F,pointer_offset(dw_input_row(P,D,ow,2),channel_idx,float),vl),T6)) */
        vfloat32m4_t vacc;
        qcp_p_copy_vfloat32m4_t(&vacc, &vb); // Initial accumulator = bias
        
        vfloat32m4_t qcpv_t1;
        qcp_p_vfmacc_vv_f32m4(&qcpv_t1, &vacc, &vi0, &vk0, vl);
        qcp_p_copy_vfloat32m4_t(&vacc, &qcpv_t1);
        qcp_p_vle32_v_f32m4(&vi0, ni0 + channel_idx, vl) /*@ where b=ni0 + channel_idx, n=vl, L=dw_span(F,ni0 + channel_idx,vl) */; // Load next i0 while FMA1 runs

        vfloat32m4_t qcpv_t2;
        qcp_p_vfmacc_vv_f32m4(&qcpv_t2, &vacc, &vi1, &vk1, vl);
        qcp_p_copy_vfloat32m4_t(&vacc, &qcpv_t2);
        qcp_p_vle32_v_f32m4(&vi1, ni1 + channel_idx, vl) /*@ where b=ni1 + channel_idx, n=vl, L=dw_span(F,ni1 + channel_idx,vl) */; // Load next i1 while FMA2 runs

        vfloat32m4_t qcpv_t3;
        qcp_p_vfmacc_vv_f32m4(&qcpv_t3, &vacc, &vi2, &vk2, vl);
        qcp_p_copy_vfloat32m4_t(&vacc, &qcpv_t3);
        qcp_p_vle32_v_f32m4(&vi2, ni2 + channel_idx, vl) /*@ where b=ni2 + channel_idx, n=vl, L=dw_span(F,ni2 + channel_idx,vl) */; // Load next i2 while FMA3 runs

        // Apply clamping
        vfloat32m4_t qcpv_t4;
        qcp_p_vfmax_vf_f32m4(&qcpv_t4, &vacc, v_min, vl);
        qcp_p_copy_vfloat32m4_t(&vacc, &qcpv_t4);
        vfloat32m4_t qcpv_t5;
        qcp_p_vfmin_vf_f32m4(&qcpv_t5, &vacc, v_max, vl);
        qcp_p_copy_vfloat32m4_t(&vacc, &qcpv_t5);

        // Store result. VSS operates concurrently with VXS and VLS in Saturn.
        qcp_p_vse32_v_f32m4((float*)current_output, &vacc, vl);

        // Advance scalar pointers for next iteration
        current_input = next_input;
        current_input_offset = next_input_offset;
        current_output += output_step;
      }
    }

    // Drain the pipeline: Process the final pixel segment.
/*@ Assert exists ST T0 T1 T2 T3 T4 T5 T6, channels==dw_channels(D) && output_width==dw_width(D) && input==dw_input(D) && weights==dw_weights(D) && output==dw_out(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_offset==dw_offset(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && params==params@pre && params!=0 && channels>0 && output_width>0 && dw_valid(F,P,W,D) && dw_distinct(W) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(v_min,lo) && dw_same(v_max,hi) && vsl_ok(32,vf) && 0<=c_rem && c_rem<=channels && channel_idx==channels-c_rem && dw_B_cursor(vf,channels,channel_idx) && dw_ptr_present(P,pointer_offset(input,0,float*)) && dw_ptr_present(P,pointer_offset(input,1,float*)) && dw_ptr_present(P,pointer_offset(input,2,float*)) && dw_ptr_get(P,pointer_offset(input,0,float*))!=0 && dw_ptr_get(P,pointer_offset(input,1,float*))!=0 && dw_ptr_get(P,pointer_offset(input,2,float*))!=0 && c_rem>0 && vl==vsl_app(vf,c_rem) && 1<=vl && vl<=c_rem && vl<=32 && w==pointer_offset(weights,4*channel_idx+4*vl,float) && output_step==word64(channels*sizeof(float)+output_increment) && i0==dw_input_row(P,D,0,0) && i1==dw_input_row(P,D,0,1) && i2==dw_input_row(P,D,0,2) && current_input==dw_table(D,ow) && current_input_offset==dw_offset_at(D,ow) && current_output==dw_output_at(D,ow)+4*channel_idx && dw_write_window(W,(float*)current_output,vl) && 0<=ow && ow<=output_width-1 && ow==output_width-1 && Zlength(T0)==32-vl && Zlength(T1)==32-vl && Zlength(T2)==32-vl && Zlength(T3)==32-vl && Zlength(T4)==32-vl && Zlength(T5)==32-vl && Zlength(T6)==32-vl && dw_result_related(W,D,O,dw_B_inner_progress(vf,F,P,D,channel_idx,vl,ow,lo,hi,O),ST) && dw_data(F) * dw_ptr_data(P) * dw_output(W,ST) * UIntArray::full(vb.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+0*vl,float),vl),T0)) * UIntArray::full(vk0.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+1*vl,float),vl),T1)) * UIntArray::full(vk1.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+2*vl,float),vl),T2)) * UIntArray::full(vk2.s,32,app(dw_vload(F,pointer_offset(weights,4*channel_idx+3*vl,float),vl),T3)) * UIntArray::full(vi0.s,32,app(dw_vload(F,pointer_offset(dw_input_row(P,D,ow,0),channel_idx,float),vl),T4)) * UIntArray::full(vi1.s,32,app(dw_vload(F,pointer_offset(dw_input_row(P,D,ow,1),channel_idx,float),vl),T5)) * UIntArray::full(vi2.s,32,app(dw_vload(F,pointer_offset(dw_input_row(P,D,ow,2),channel_idx,float),vl),T6)) */
    vfloat32m4_t vacc;
    qcp_p_copy_vfloat32m4_t(&vacc, &vb);
    vfloat32m4_t qcpv_t6;
    qcp_p_vfmacc_vv_f32m4(&qcpv_t6, &vacc, &vi0, &vk0, vl);
    qcp_p_copy_vfloat32m4_t(&vacc, &qcpv_t6);
    vfloat32m4_t qcpv_t7;
    qcp_p_vfmacc_vv_f32m4(&qcpv_t7, &vacc, &vi1, &vk1, vl);
    qcp_p_copy_vfloat32m4_t(&vacc, &qcpv_t7);
    vfloat32m4_t qcpv_t8;
    qcp_p_vfmacc_vv_f32m4(&qcpv_t8, &vacc, &vi2, &vk2, vl);
    qcp_p_copy_vfloat32m4_t(&vacc, &qcpv_t8);

    vfloat32m4_t qcpv_t9;
    qcp_p_vfmax_vf_f32m4(&qcpv_t9, &vacc, v_min, vl);
    qcp_p_copy_vfloat32m4_t(&vacc, &qcpv_t9);
    vfloat32m4_t qcpv_t10;
    qcp_p_vfmin_vf_f32m4(&qcpv_t10, &vacc, v_max, vl);
    qcp_p_copy_vfloat32m4_t(&vacc, &qcpv_t10);

    qcp_p_vse32_v_f32m4((float*)current_output, &vacc, vl);

    // Strip-mining bookkeeping
    c_rem -= vl;
    channel_idx += vl;
  }
}
