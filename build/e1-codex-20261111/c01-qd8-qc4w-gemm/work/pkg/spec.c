/* Original A/Bopt; [VEKTO-C-017b] excludes NaN at inputs and every FP stage.
 * [VEKTO-C-018] disjoint inputs/output; approved cn_stride layout retained.
 * NEON contract is stronger: no numeric restriction is needed on A alone. */
#include "proof/c/model.h"
void test_neon(size_t mr,size_t nc,size_t kc,const int8_t* a,size_t a_stride,
 const void* w,float* c,size_t cm_stride,size_t cn_stride,
 const struct xnn_f32_qc4w_minmax_params* params,
 const struct xnn_qd8_quantization_params* quantization_params)
/*@ With (A:list Z) (Ps:list panel) (zp:Z) (inv:fp32) (lo:fp32) (hi:fp32) (O0:list (option fp32)) (N:Z) (K:Z) (ab:Z) (Wbase:Z) (cb:Z) (S:Z) (pa:Z) (qa:Z) (AS:Z) (CM:Z)
 Require mr==1 && nc>0 && kc>0 && a!=0 && w!=0 && c!=0 && AS==a_stride && CM==cm_stride && N==nc && K==kc && ab==a && Wbase==w && cb==c && S==cn_stride && pa==params && qa==quantization_params &&
 domain(mr,nc,kc,Ps,cn_stride) && capacity(nc,kc,cn_stride,a,w,c) &&
 output_layout(nc,cn_stride) && params!=0 && quantization_params!=0 &&
 CharArray::full(a,a_extent(kc),A) * packed(kc,w,Ps) * FloatArray::mixed_full(c,output_extent(nc,cn_stride),O0) *
 store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) *
 store(field_addr(pointer_offset(quantization_params,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,zero_point),int,zp) *
 store(field_addr(pointer_offset(quantization_params,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,inv_scale),float,inv)
 Ensure CharArray::full(ab,a_extent(K),A) * packed(K,Wbase,Ps) *
 output_ref(cb,output_extent(N,S),
   reference_output(N,S,reference_values(K,N,zp,A,Ps,inv,lo,hi),O0)) *
 store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) *
 store(field_addr(pointer_offset(quantization_params,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,zero_point),int,zp) *
 store(field_addr(pointer_offset(quantization_params,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,inv_scale),float,inv) */;

void test_rvv(size_t mr,size_t nc,size_t kc,const int8_t* a,size_t a_stride,
 const void* w,float* c,size_t cm_stride,size_t cn_stride,
 const struct xnn_f32_qc4w_minmax_params* params,
 const struct xnn_qd8_quantization_params* quantization_params)
/*@ With (A:list Z) (Ps:list panel) (zp:Z) (inv:fp32) (lo:fp32) (hi:fp32) (O0:list (option fp32)) (N:Z) (K:Z) (ab:Z) (Wbase:Z) (cb:Z) (S:Z) (pa:Z) (qa:Z) (AS:Z) (CM:Z)
 Require mr==1 && nc>0 && kc>0 && a!=0 && w!=0 && c!=0 && AS==a_stride && CM==cm_stride && N==nc && K==kc && ab==a && Wbase==w && cb==c && S==cn_stride && pa==params && qa==quantization_params &&
 domain(mr,nc,kc,Ps,cn_stride) && capacity(nc,kc,cn_stride,a,w,c) &&
 c017b(kc,zp,A,Ps,inv,lo,hi) && output_layout(nc,cn_stride) && params!=0 && quantization_params!=0 &&
 CharArray::full(a,a_extent(kc),A) * packed(kc,w,Ps) * FloatArray::mixed_full(c,output_extent(nc,cn_stride),O0) *
 store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) *
 store(field_addr(pointer_offset(quantization_params,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,zero_point),int,zp) *
 store(field_addr(pointer_offset(quantization_params,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,inv_scale),float,inv)
 Ensure CharArray::full(ab,a_extent(K),A) * packed(K,Wbase,Ps) *
 output_ref(cb,output_extent(N,S),
   reference_output(N,S,reference_values(K,N,zp,A,Ps,inv,lo,hi),O0)) *
 store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) *
 store(field_addr(pointer_offset(quantization_params,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,zero_point),int,zp) *
 store(field_addr(pointer_offset(quantization_params,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,inv_scale),float,inv) */;

int equivalent(size_t mr,size_t nc,size_t kc,const int8_t* a,const void* w,
 float* left,float* right,size_t cn_stride,
 const struct xnn_f32_qc4w_minmax_params* params,
 const struct xnn_qd8_quantization_params* quantization_params)
/*@ With (A:list Z) (Ps:list panel) (zp:Z) (inv:fp32) (lo:fp32) (hi:fp32) (O0:list (option fp32))
 Require domain(mr,nc,kc,Ps,cn_stride) &&
 capacity(nc,kc,cn_stride,a,w,left) && capacity(nc,kc,cn_stride,a,w,right) &&
 c017b(kc,zp,A,Ps,inv,lo,hi) && output_layout(nc,cn_stride) && params!=0 && quantization_params!=0 &&
 CharArray::full(a,a_extent(kc),A) * packed(kc,w,Ps) *
 FloatArray::mixed_full(left,output_extent(nc,cn_stride),O0) *
 FloatArray::mixed_full(right,output_extent(nc,cn_stride),O0) *
 store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) *
 store(field_addr(pointer_offset(quantization_params,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,zero_point),int,zp) *
 store(field_addr(pointer_offset(quantization_params,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,inv_scale),float,inv)
 Ensure exists (L:list (option fp32)) (R:list (option fp32)), __return==1 && output_related(L,R) &&
 CharArray::full(a,a_extent(kc),A) * packed(kc,w,Ps) * FloatArray::mixed_full(left,output_extent(nc,cn_stride),L) *
 FloatArray::mixed_full(right,output_extent(nc,cn_stride),R) *
 store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) *
 store(field_addr(pointer_offset(quantization_params,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,zero_point),int,zp) *
 store(field_addr(pointer_offset(quantization_params,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,inv_scale),float,inv) */
{
 test_neon(mr,nc,kc,a,0,w,left,0,cn_stride,params,quantization_params);
 test_rvv(mr,nc,kc,a,0,w,right,0,cn_stride,params,quantization_params);
 return 1;
}
