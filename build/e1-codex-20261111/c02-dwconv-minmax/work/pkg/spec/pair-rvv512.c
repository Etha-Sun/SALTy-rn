/* [VEKTO-C-018] Inputs/read-only memory and outputs are separated.
   The public universal observation claim is REFUTED by CallObservation.v.
   A same-body caller separately proves both original named-result contracts.
   No kernel C statement or public kernel Require is changed. */
typedef unsigned long long size_t;
typedef long long intptr_t;
struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };
#define XNN_OOB_READS
#include "/srv/home/yuechunsun/tools/lean/build/e1-codex-20261111/c02-dwconv-minmax/work/pkg/contracts/model/memory.h"
/*@ Import Coq Require Import VektoRvv.RvvModel Dwconv.PairObservation */
/*@ Extern Coq (dw_pair_observed:Geometry->Geometry->DwOutput->DwOutput->Prop) */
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
 Ensure exists O2, dw_result_related(W,D,O,dw_A_result(F,P,D,lo,hi,O),O2) && dw_data(F) * dw_ptr_data(P) * dw_output(W,O2) */;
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
 Require params!=0 && channels>0 && output_width>0 && channels==dw_channels(D) && output_width==dw_width(D) && input==dw_input(D) && weights==dw_weights(D) && output==dw_out(D) && input_stride==dw_input_stride(D) && output_increment==dw_out_increment(D) && input_offset==dw_offset(D) && input_pixel_stride==dw_pixel_stride(D) && zero==dw_zero_ptr(D) && dw_valid(F,P,W,D) && dw_distinct(W) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && vsl_ok(64,vf) && dw_data(F) * dw_ptr_data(P) * dw_output(W,O)
 Ensure exists O2, dw_result_related(W,D,O,dw_B_result(vf,F,P,D,lo,hi,O),O2) && dw_data(F) * dw_ptr_data(P) * dw_output(W,O2) */;
int equivalent(size_t channels, size_t output_width, const float** input,
 const float* weights, float* left, float* right, intptr_t input_stride,
 size_t output_increment, size_t input_offset, size_t input_pixel_stride,
 const float* zero, const struct xnn_f32_minmax_params* params)
/*@ With (DA:Geometry) (DB:Geometry) (F:DwROMap) (P:DwPtrMap) (WA:list Z) (WB:list Z) (OA:DwOutput) (OB:DwOutput) (lo:fp32) (hi:fp32) (vf:Z->Z)
 Require params!=0 && channels>0 && output_width>0 && channels==dw_channels(DA) && output_width==dw_width(DA) && input==dw_input(DA) && weights==dw_weights(DA) && input_stride==dw_input_stride(DA) && output_increment==dw_out_increment(DA) && input_offset==dw_offset(DA) && input_pixel_stride==dw_pixel_stride(DA) && zero==dw_zero_ptr(DA) && channels==dw_channels(DB) && output_width==dw_width(DB) && input==dw_input(DB) && weights==dw_weights(DB) && input_stride==dw_input_stride(DB) && output_increment==dw_out_increment(DB) && input_offset==dw_offset(DB) && input_pixel_stride==dw_pixel_stride(DB) && zero==dw_zero_ptr(DB) && left==dw_out(DA) && right==dw_out(DB) && dw_valid(F,P,WA,DA) && dw_valid(F,P,WB,DB) && dw_distinct(WA) && dw_distinct(WB) && dw_present(F,&(params->scalar.min)) && dw_present(F,&(params->scalar.max)) && dw_same(lo,dw_get(F,&(params->scalar.min))) && dw_same(hi,dw_get(F,&(params->scalar.max))) && vsl_ok(64,vf) && dw_data(F) * dw_ptr_data(P) * dw_output(WA,OA) * dw_output(WB,OB)
 Ensure exists (A:DwOutput) (B:DwOutput), __return==1 && dw_result_related(WA,DA,OA,dw_A_result(F,P,DA,lo,hi,OA),A) && dw_result_related(WB,DB,OB,dw_B_result(vf,F,P,DB,lo,hi,OB),B) && dw_pair_observed(DA,DB,A,B) && dw_data(F) * dw_ptr_data(P) * dw_output(WA,A) * dw_output(WB,B) */
{
 test_neon(channels,output_width,input,weights,left,input_stride,output_increment,input_offset,input_pixel_stride,zero,params)
 /*@ where D=DA,F=F,P=P,W=WA,O=OA,lo=lo,hi=hi */;
 test_rvv(channels,output_width,input,weights,right,input_stride,output_increment,input_offset,input_pixel_stride,zero,params)
 /*@ where D=DB,F=F,P=P,W=WB,O=OB,lo=lo,hi=hi,vf=vf */;
 return 1;
}
