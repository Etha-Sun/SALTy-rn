#ifndef FLOAT_EXTENSIONS_H
#define FLOAT_EXTENSIONS_H
#include <string.h>
struct xnn_f32_lrelu_params { struct { float slope; } scalar; };
typedef struct { int32_t lane[4]; } int32x4_t;
typedef struct { int32_t lane[RVV_CAP]; } vint32m8_t;
typedef struct { _Bool lane[RVV_CAP]; } vbool4_t;
float32x4_t vsubq_f32(float32x4_t a, float32x4_t b);
vfloat32m8_t __riscv_vfsub_vv_f32m8(vfloat32m8_t a, vfloat32m8_t b, size_t vl);
float f32_sub(float a, float b);
float32x4_t vmulq_f32(float32x4_t a, float32x4_t b);
vfloat32m8_t __riscv_vfmul_vv_f32m8(vfloat32m8_t a, vfloat32m8_t b, size_t vl);
float f32_mul(float a, float b);
float32x4_t vdivq_f32(float32x4_t a, float32x4_t b);
vfloat32m8_t __riscv_vfdiv_vv_f32m8(vfloat32m8_t a, vfloat32m8_t b, size_t vl);
float f32_div(float a, float b);
float32x4_t vld1q_dup_f32(const float *p);
vfloat32m8_t __riscv_vfmul_vf_f32m8(vfloat32m8_t a, float b, size_t vl);
float32x4_t vsqrtq_f32(float32x4_t a);
vfloat32m8_t __riscv_vfsqrt_v_f32m8(vfloat32m8_t a, size_t vl);
float32x4_t vminq_f32(float32x4_t a,float32x4_t b);
vfloat32m8_t __riscv_vfmin_vv_f32m8(vfloat32m8_t a,vfloat32m8_t b,size_t vl);
float32x4_t vmaxq_f32(float32x4_t a,float32x4_t b);
vfloat32m8_t __riscv_vfmax_vv_f32m8(vfloat32m8_t a,vfloat32m8_t b,size_t vl);
vbool4_t __riscv_vmfne_vv_f32m8_b4(vfloat32m8_t a,vfloat32m8_t b,size_t vl);
vfloat32m8_t __riscv_vmerge_vvm_f32m8(vfloat32m8_t a,vfloat32m8_t b,vbool4_t mask,size_t vl);

/*@ logic integer repr32(float x); logic float from_repr32(integer u); */
/*@ assigns \nothing; ensures same_float(from_repr32(\result),x); */
uint32_t float_bits(float x);
/*@ assigns \nothing; ensures same_float(\result,from_repr32(u)); */
float bits_float(uint32_t u);
float32x4_t vdupq_n_f32(float x);
int32x4_t vmovq_n_s32(int32_t x);
uint32x4_t vmovq_n_u32(uint32_t x);
int32x4_t vreinterpretq_s32_f32(float32x4_t a);
float32x4_t vreinterpretq_f32_u32(uint32x4_t a);
uint32x4_t vcltq_s32(int32x4_t a,int32x4_t b);
uint32x4_t vorrq_u32(uint32x4_t a,uint32x4_t b);
float32x4_t vbslq_f32(uint32x4_t m,float32x4_t a,float32x4_t b);
float32x4_t vabsq_f32(float32x4_t a);
uint32x4_t vcaltq_f32(float32x4_t a,float32x4_t b);
vint32m8_t __riscv_vreinterpret_v_f32m8_i32m8(vfloat32m8_t a);
vuint32m8_t __riscv_vreinterpret_v_f32m8_u32m8(vfloat32m8_t a);
vfloat32m8_t __riscv_vreinterpret_v_u32m8_f32m8(vuint32m8_t a);
vbool4_t __riscv_vmslt_vx_i32m8_b4(vint32m8_t a,int32_t b,size_t vl);
vbool4_t __riscv_vmfgt_vf_f32m8_b4(vfloat32m8_t a,float b,size_t vl);
vfloat32m8_t __riscv_vfabs_v_f32m8(vfloat32m8_t a,size_t vl);
vfloat32m8_t __riscv_vfadd_vf_f32m8(vfloat32m8_t a,float b,size_t vl);
vfloat32m8_t __riscv_vfsub_vf_f32m8(vfloat32m8_t a,float b,size_t vl);
vfloat32m8_t __riscv_vfsgnj_vv_f32m8(vfloat32m8_t a,vfloat32m8_t b,size_t vl);
vuint32m8_t __riscv_vor_vx_u32m8(vuint32m8_t a,uint32_t b,size_t vl);
float f32_sqrt(float x);
/*@ logic float fp_sqrt32(float x); */
/*@ ghost
/@ requires sqrt_point_source: same_float(x,y);
    requires sqrt_point_value: same_value(r,fp_sqrt32(x));
    terminates \true; assigns \nothing;
    ensures sqrt_point_result: same_value(r,fp_sqrt32(y)); @/
void proof_sqrt_point(float x,float y,float r) {}
/@ requires sqrt_transport_store: same_float(r,lane);
    requires sqrt_transport_value: same_value(lane,fp_sqrt32(x));
    terminates \true; assigns \nothing;
    ensures sqrt_transport_result: same_value(r,fp_sqrt32(x)); @/
void proof_sqrt_transport(float r,float lane,float x) {}
/@ requires sqrt_join_left: same_value(a,fp_sqrt32(x));
    requires sqrt_join_right: same_value(b,fp_sqrt32(x));
    terminates \true; assigns \nothing;
    ensures sqrt_join_result: same_value(a,b); @/
void proof_sqrt_join(float a,float b,float x) {}
*/
/*@ \wp::strategy SqrtPointSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy SqrtPointFilter:
      \tactic("Wp.filter",\children(SqrtPointSMT)),SqrtPointSMT;
    \wp::proof SqrtPointSMT: proof_sqrt_point,proof_sqrt_transport,proof_sqrt_join;
    \wp::proof SqrtPointFilter: sqrt_harness_all,sqrt_harness_point,sqrt_last_lane,sqrt_last_store,sqrt_last_value,sqrt_rvv_store,sqrt_rvv_prefix;
*/

/*@ ghost
/@ requires sqrt4_read: \valid_read(p+(0..3));
    requires sqrt4_source: \forall integer j; 0<=j<4 ==> same_float(x.lane[j],p[j]);
    requires sqrt4_value: \forall integer j; 0<=j<4 ==> same_value(y.lane[j],fp_sqrt32(x.lane[j]));
    terminates \true; assigns \nothing;
    ensures sqrt4_points: \forall integer j; 0<=j<4 ==> same_value(y.lane[j],fp_sqrt32(p[j])); @/
void proof_sqrt4_input(const float *p,float32x4_t x,float32x4_t y) {
  /@ loop invariant sqrt4_bounds: 0<=j<=4;
      loop invariant sqrt4_prefix: \forall integer k; 0<=k<j ==> same_value(y.lane[k],fp_sqrt32(p[k]));
      loop assigns j; loop variant 4-j; @/
  for(size_t j=0;j<4;j++) proof_sqrt_point(x.lane[j],p[j],y.lane[j]);
}
/@ requires sqrt2_read: \valid_read(p+(0..1));
    requires sqrt2_source: \forall integer j; 0<=j<2 ==> same_float(x.lane[j],p[j]);
    requires sqrt2_value: \forall integer j; 0<=j<2 ==> same_value(y.lane[j],fp_sqrt32(x.lane[j]));
    requires sqrt2_low: \forall integer j; 0<=j<2 ==> same_float(low.lane[j],y.lane[j]);
    terminates \true; assigns \nothing;
    ensures sqrt2_points: \forall integer j; 0<=j<2 ==> same_value(low.lane[j],fp_sqrt32(p[j])); @/
void proof_sqrt2_input(const float *p,float32x4_t x,float32x4_t y,float32x2_t low) {
  /@ loop invariant sqrt2_bounds: 0<=j<=2;
      loop invariant sqrt2_prefix: \forall integer k; 0<=k<j ==> same_value(low.lane[k],fp_sqrt32(p[k]));
      loop assigns j; loop variant 2-j; @/
  for(size_t j=0;j<2;j++) {
    proof_sqrt_point(x.lane[j],p[j],y.lane[j]);
    proof_sqrt_transport(low.lane[j],y.lane[j],p[j]);
  }
}
*/
/*@ ghost
/@ requires sqrt_extend_bound: count<SIZE_MAX;
    requires sqrt_extend_readsrc: \valid_read(src+(0..count));
    requires sqrt_extend_readout: \valid_read(dst+(0..count));
    requires sqrt_extend_prefix: \forall integer j; 0<=j<count ==> same_value(dst[j],fp_sqrt32(src[j]));
    requires sqrt_extend_point: same_value(dst[count],fp_sqrt32(src[count]));
    terminates \true; assigns \nothing;
    ensures sqrt_extend_result: \forall integer j; 0<=j<count+1 ==> same_value(dst[j],fp_sqrt32(src[j])); @/
void proof_sqrt_prefix_extend(const float *src,const float *dst,size_t count) {}
*/
/*@ ghost
/@ requires sqrtvl_bound: vl<=32;
    requires sqrtvl_read: \valid_read(p+(0..vl-1));
    requires sqrtvl_source: \forall integer j; 0<=j<vl ==> same_float(x.lane[j],p[j]);
    requires sqrtvl_value: \forall integer j; 0<=j<vl ==> same_value(y.lane[j],fp_sqrt32(x.lane[j]));
    terminates \true; assigns \nothing;
    ensures sqrtvl_points: \forall integer j; 0<=j<vl ==> same_value(y.lane[j],fp_sqrt32(p[j])); @/
void proof_sqrtvl_input(const float *p,vfloat32m8_t x,vfloat32m8_t y,size_t vl) {
  /@ loop invariant sqrtvl_bounds: 0<=j<=vl;
      loop invariant sqrtvl_prefix: \forall integer k; 0<=k<j ==> same_value(y.lane[k],fp_sqrt32(p[k]));
      loop assigns j; loop variant vl-j; @/
  for(size_t j=0;j<vl;j++) proof_sqrt_point(x.lane[j],p[j],y.lane[j]);
}
*/
/*@ ghost
/@ terminates \true; assigns \nothing;
    ensures sqrt_magnitude_mod: (u & 2147483647)==u%2147483648; @/
void proof_sqrt_magnitude_mod(uint32_t u) {}
/@ requires same_float(from_repr32(u),x);
    terminates \true; assigns \nothing;
    ensures sqrt_word_zero: (u%2147483648==0) <==> \eq_float(x,(float)0.0); @/
void proof_sqrt_word_zero(uint32_t u,float x) {}
/@ requires same_float(from_repr32(u),x);
    terminates \true; assigns \nothing;
    ensures sqrt_word_sign: !\is_NaN(x) ==> ((u>=2147483648) <==> (\sign(x)==\sign((float)-1.0))); @/
void proof_sqrt_word_sign(uint32_t u,float x) {}
/@ requires same_float(from_repr32(u),x);
    terminates \true; assigns \nothing;
    ensures sqrt_word_nan: (u%2147483648>2139095040) <==> \is_NaN(x); @/
void proof_sqrt_word_nan(uint32_t u,float x) {
  if (u<UINT32_C(0x80000000)) {
    /@ assert sqrt_low_mod: u%2147483648==u; @/
    if (u>UINT32_C(0x7f800000)) {
      /@ assert sqrt_low_nan: \is_NaN(x); @/
    } else {
      /@ assert sqrt_low_not_nan: !\is_NaN(x); @/
    }
  } else {
    /@ assert sqrt_high_mod: u%2147483648==u-2147483648; @/
    if (u>UINT32_C(0xff800000)) {
      /@ assert sqrt_high_nan: \is_NaN(x); @/
    } else {
      /@ assert sqrt_high_not_nan: !\is_NaN(x); @/
    }
  }
}
/@ requires same_float(from_repr32(u),x);
    terminates \true; assigns \nothing;
    ensures sqrt_word_inf: (u%2147483648==2139095040) <==> \is_infinite(x); @/
void proof_sqrt_word_inf(uint32_t u,float x) {
  if (u<UINT32_C(0x80000000)) {
    /@ assert sqrt_inf_low_mod: u%2147483648==u; @/
    if (u==UINT32_C(0x7f800000)) {
      /@ assert sqrt_low_inf: \is_infinite(x); @/
    } else {
      /@ assert sqrt_low_not_inf: !\is_infinite(x); @/
    }
  } else {
    /@ assert sqrt_inf_high_mod: u%2147483648==u-2147483648; @/
    if (u==UINT32_C(0xff800000)) {
      /@ assert sqrt_high_inf: \is_infinite(x); @/
    } else {
      /@ assert sqrt_high_not_inf: !\is_infinite(x); @/
    }
  }
}
*/
/*@ \wp::strategy SqrtClassSMT: \prover("z3",30),\prover("cvc5",30);
    \wp::strategy SqrtMagnitude:
      \tactic("Wp.modmask",\ingoal(A & 2147483647),\children(SqrtClassSMT)),SqrtClassSMT;
    \wp::proof SqrtMagnitude: proof_sqrt_magnitude_mod;
    \wp::proof SqrtClassSMT: proof_sqrt_word_zero,proof_sqrt_word_sign,proof_sqrt_word_nan,proof_sqrt_word_inf;
*/
/*@ ghost
/@ terminates \true; assigns \nothing;
    ensures sqrt_word_sign_bit: ((u & 2147483648)!=0) <==> (u>=2147483648); @/
void proof_sqrt_sign_bit(uint32_t u) {}
*/
/*@ \wp::strategy SqrtBitSign:
      \tactic("Wp.bittestrange",\ingoal(B:bit_test(U,31)),\select(B),\children(SqrtClassSMT)),SqrtClassSMT;
    \wp::proof SqrtBitSign: proof_sqrt_sign_bit;
*/
/*@ predicate same_double(double a,double b) =
      (\is_NaN(a) && \is_NaN(b)) ||
      ((\eq_double(a,b) || (\is_NaN(a) && \is_NaN(b))) && \sign(a)==\sign(b)); */
/*@ ghost
/@ requires same_float(a,b);
    terminates \true; assigns \nothing;
    ensures sqrt_double_cast_same: same_double((double)a,(double)b); @/
void proof_sqrt_double_cast(float a,float b) {}
/@ requires same_double(a,b);
    terminates \true; assigns \nothing;
    ensures sqrt_double_square_same: same_double(\mul_double(a,a),\mul_double(b,b));
    ensures sqrt_double_square_non_nan: !\is_NaN(a) ==> !\is_NaN(\mul_double(a,a)); @/
void proof_sqrt_double_square(double a,double b) {}
/@ requires !\is_NaN(x) && !\is_infinite(x);
    requires \sign(x)==\sign((float)1.0) && !\eq_float(x,(float)0.0);
    terminates \true; assigns \nothing;
    ensures sqrt_search_positive: \lt_double((double)0.0,(double)x);
    ensures sqrt_search_initial_upper: \lt_double((double)x,
      \mul_double((double)from_repr32(1602224128),(double)from_repr32(1602224128))); @/
void proof_sqrt_search_initial(float x) {}
*/
/*@ \wp::proof SqrtClassSMT: proof_sqrt_double_cast,proof_sqrt_double_square,proof_sqrt_search_initial; */
/*@ ghost
/@ requires u<=1602224128;
    requires same_double(y,(double)from_repr32(u));
    terminates \true; assigns \nothing;
    ensures sqrt_search_square_same: same_double(\mul_double(y,y),
      \mul_double((double)from_repr32(u),(double)from_repr32(u)));
    ensures sqrt_search_square_notnan: !\is_NaN(\mul_double(y,y)); @/
void proof_sqrt_search_square(uint32_t u,double y) {
  /@ assert sqrt_search_word_notnan: !\is_NaN(from_repr32(u)); @/
}
*/
/*@ \wp::proof SqrtClassSMT: proof_sqrt_search_square; */

/*@ ghost
/@ requires u<=1602224128;
    requires same_double(y,(double)from_repr32(u));
    requires !\is_NaN(x);
    requires !\le_double(\mul_double(y,y),x);
    terminates \true; assigns \nothing;
    ensures sqrt_search_upper: \lt_double(x,
      \mul_double((double)from_repr32(u),(double)from_repr32(u))); @/
void proof_sqrt_search_upper(uint32_t u,double y,double x) {
  proof_sqrt_search_square(u,y);
}
*/
/*@ \wp::proof SqrtClassSMT: proof_sqrt_search_upper; */

/*@ lemma fp_sqrt_congruence: \forall float a,b; same_float(a,b) ==> same_value(fp_sqrt32(a), fp_sqrt32(b)); */

/*@ lemma sqrt_codec_non_nan_value:
      \forall float x; !\is_NaN(x) ==> same_float(from_repr32(repr32(x)),x);
    \wp::proof SqrtClassSMT: sqrt_codec_non_nan_value;
*/
/*@ lemma sqrt_codec_encoding_uint32:
      \forall float x; 0<=repr32(x)<=4294967295;
    \wp::proof SqrtClassSMT: sqrt_codec_encoding_uint32;
*/
#endif
