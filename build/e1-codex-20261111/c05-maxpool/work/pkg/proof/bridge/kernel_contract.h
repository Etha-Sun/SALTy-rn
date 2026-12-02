/* [VEKTO-C-018] input/output disjoint ownership.
 * [VEKTO-C-031] both C calls defined; same-object pointer arithmetic is
 * a caller condition, its flat-address consequences are in mp_c031_geometry.
 * Unwritten output/padding remains arbitrary (unified rulings 25/26).
 * Exact binary32 values and the original unwritten frame are observed.
 * All ordinary callee bodies still require independent proofs and closure. */
typedef unsigned long long size_t;
typedef unsigned long long uintptr_t;
typedef long long ptrdiff_t;
struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };
#define XNN_OOB_READS
/*@ Import Coq Require Import MaxPool.C031 MaxPool.C017 */
/*@ Extern Coq (MPFloatMap :: *) (MPPtrMap :: *) (MPOutput :: *) */
/*@ Extern Coq
 (mp_c017:MPFloatMap->MPPtrMap->Z->Z->Z->Z->Z->Z->Z->fp32->fp32->Prop)
 (mp_word64:Z->Prop)
 (mp_geometry_any:MPFloatMap->list Z->MPPtrMap->list Z->Z->Z->Z->Z->Z->Z->Z->Z->Z->Prop)
 (mp_c031_geometry:MPPtrMap->Z->Z->Z->Z->Z->Z->Z->Z->Z->Prop)
 (mp_params_present:MPFloatMap->Z->Z->fp32->fp32->Prop)
 (mp_input_mem:MPFloatMap->list Z->MPPtrMap->Assertion)
 (mp_out:list Z->MPOutput->Assertion)
 (mp_complete:MPFloatMap->MPPtrMap->MPOutput->Z->Z->Z->Z->Z->Z->Z->Z->Z->fp32->fp32->MPOutput) */

/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Extern Coq (vsl_ok:Z->(Z->Z)->Prop) */
void test_neon(size_t output_pixels, size_t kernel_elements, size_t channels, const float **input, size_t input_offset, size_t input_pixel_stride, float *output, size_t input_increment, size_t output_increment, const struct xnn_f32_minmax_params *params)
/*@ With (F:MPFloatMap) (U:list Z) (PT:MPPtrMap) (W:list Z) (old:MPOutput) (lo:fp32) (hi:fp32)
 Require 0<output_pixels && 0<channels && params!=0 && mp_word64(output_pixels) && mp_word64(kernel_elements) && mp_word64(channels) && mp_word64(input_offset) && mp_word64(input_pixel_stride) && mp_word64(input_increment) && mp_word64(output_increment) && mp_word64(input) && mp_word64(output) && mp_word64(params) && mp_geometry_any(F,U,PT,W,output_pixels,kernel_elements,channels,input,input_offset,input_pixel_stride,input_increment,output,output_increment) && mp_c031_geometry(PT,output_pixels,kernel_elements,channels,input,input_offset,input_pixel_stride,input_increment,output,output_increment) && mp_params_present(F,&(params->scalar.min),&(params->scalar.max),lo,hi) && mp_input_mem(F,U,PT) * mp_out(W,old)
 Ensure mp_input_mem(F,U,PT) * mp_out(W,mp_complete(F,PT,old,output_pixels@pre,kernel_elements@pre,channels@pre,input@pre,input_offset@pre,input_pixel_stride@pre,input_increment@pre,output@pre,output_increment@pre,lo,hi)) */;
void test_rvv(size_t output_pixels, size_t kernel_elements, size_t channels, const float **input, size_t input_offset, size_t input_pixel_stride, float *output, size_t input_increment, size_t output_increment, const struct xnn_f32_minmax_params *params)
/*@ With (F:MPFloatMap) (U:list Z) (PT:MPPtrMap) (W:list Z) (old:MPOutput) (lo:fp32) (hi:fp32) (vf:Z -> Z)
 Require vsl_ok(32,vf) && 0<output_pixels && 0<channels && params!=0 && mp_word64(output_pixels) && mp_word64(kernel_elements) && mp_word64(channels) && mp_word64(input_offset) && mp_word64(input_pixel_stride) && mp_word64(input_increment) && mp_word64(output_increment) && mp_word64(input) && mp_word64(output) && mp_word64(params) && mp_geometry_any(F,U,PT,W,output_pixels,kernel_elements,channels,input,input_offset,input_pixel_stride,input_increment,output,output_increment) && mp_c031_geometry(PT,output_pixels,kernel_elements,channels,input,input_offset,input_pixel_stride,input_increment,output,output_increment) && mp_params_present(F,&(params->scalar.min),&(params->scalar.max),lo,hi) && mp_c017(F,PT,output_pixels,kernel_elements,channels,input,input_offset,input_pixel_stride,input_increment,lo,hi) && mp_input_mem(F,U,PT) * mp_out(W,old)
 Ensure mp_input_mem(F,U,PT) * mp_out(W,mp_complete(F,PT,old,output_pixels@pre,kernel_elements@pre,channels@pre,input@pre,input_offset@pre,input_pixel_stride@pre,input_increment@pre,output@pre,output_increment@pre,lo,hi)) */;
