/* Public sequential replay specification. Both strong kernel body proofs
 * are mandatory before this caller can be considered closed. Return 1 is a
 * proof witness; the Ensure retains the full exact output-map obligation. */
#include "proof/bridge/kernel_contract.h"
/*@ Import Coq Require Import MaxPool.ProgramEq */
int equivalent(size_t output_pixels, size_t kernel_elements, size_t channels, const float **input, size_t input_offset, size_t input_pixel_stride, float *output, size_t input_increment, size_t output_increment, const struct xnn_f32_minmax_params *params)
/*@ With (F:MPFloatMap) (U:list Z) (PT:MPPtrMap) (W:list Z) (old:MPOutput) (lo:fp32) (hi:fp32) (vf:Z -> Z)
 Require vsl_ok(32,vf) && 0<output_pixels && 0<channels && params!=0 && mp_word64(output_pixels) && mp_word64(kernel_elements) && mp_word64(channels) && mp_word64(input_offset) && mp_word64(input_pixel_stride) && mp_word64(input_increment) && mp_word64(output_increment) && mp_word64(input) && mp_word64(output) && mp_word64(params) && mp_geometry_any(F,U,PT,W,output_pixels,kernel_elements,channels,input,input_offset,input_pixel_stride,input_increment,output,output_increment) && mp_c031_geometry(PT,output_pixels,kernel_elements,channels,input,input_offset,input_pixel_stride,input_increment,output,output_increment) && mp_params_present(F,&(params->scalar.min),&(params->scalar.max),lo,hi) && mp_c017(F,PT,output_pixels,kernel_elements,channels,input,input_offset,input_pixel_stride,input_increment,lo,hi) && mp_input_mem(F,U,PT) * mp_out(W,old)
 Ensure __return==1 && mp_input_mem(F,U,PT) * mp_out(W,mp_complete(F,PT,old,output_pixels@pre,kernel_elements@pre,channels@pre,input@pre,input_offset@pre,input_pixel_stride@pre,input_increment@pre,output@pre,output_increment@pre,lo,hi)) */
{
  test_neon(output_pixels,kernel_elements,channels,input,input_offset,input_pixel_stride,output,input_increment,output_increment,params) /*@ where F=F,U=U,PT=PT,W=W,old=old,lo=lo,hi=hi */;
  test_rvv(output_pixels,kernel_elements,channels,input,input_offset,input_pixel_stride,output,input_increment,output_increment,params) /*@ where F=F,U=U,PT=PT,W=W,old=mp_complete(F,PT,old,output_pixels,kernel_elements,channels,input,input_offset,input_pixel_stride,input_increment,output,output_increment,lo,hi),lo=lo,hi=hi,vf=vf */;
  return 1;
}
