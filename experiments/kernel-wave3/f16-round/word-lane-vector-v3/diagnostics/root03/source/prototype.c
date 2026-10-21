#include "shim.h"
#include <math.h>

/* New implementation: vector float lanes carry raw uint32 words.
 * This file is not a proof patch for the original float-lane shim. */
/*@
 logic integer repr32(float x);
 logic float from_repr32(integer w);
 predicate wl_same(float a,float b)=
   (\eq_float(a,b)||(\is_NaN(a)&&\is_NaN(b))) &&
   ((\is_NaN(a)&&\is_NaN(b))||\sign(a)==\sign(b));
 logic integer wl_raw{L}(float *p,integer j)=((uint32_t*)p)[j];
 logic integer wl_encode(float x)=\is_NaN(x)?0x7fc00000:repr32(x);
*/

/*@ requires j<32; requires \valid_read(p+j);
    terminates \true; assigns \nothing;
    ensures \result==wl_raw{Pre}(p,j); */
uint32_t wl_load_word(const float *p,size_t j) {
  uint32_t u;
  memcpy(&u,p+j,sizeof u);
  /*@ assert raw_copied: u==((uint32_t*)p)[j]; */
  return u;
}

/*@ terminates \true; assigns \nothing;
    ensures wl_same(\result,from_repr32(u)); */
float wl_decode(uint32_t u) {
  float x; memcpy(&x,&u,sizeof x); return x;
}

/*@ terminates \true; assigns \nothing;
    ensures \result==wl_encode(x); */
uint32_t wl_encode_value(float x) {
  if (x!=x) return UINT32_C(0x7fc00000);
  /*@ assert nonnan_branch: !\is_NaN(x); */
  /*@ assert encoder_range: 0<=repr32(x)<4294967296; */
  float y=0.0f;
  y=x;
  /*@ assert stored_word: *((uint32_t*)&y)==repr32(x); */
  uint32_t u;
Stored:
  memcpy(&u,&y,sizeof u);
  /*@ assert copied_word: u==\at(*((uint32_t*)&y),Stored); */
  return u;
}


/*@ \wp::strategy MaskSMT: \prover("z3","cvc5",30);
    \wp::strategy MaskBits32:
      \tactic("Wp.bitwised",\param("Wp.bitwised.range",32),\children(MaskSMT)),MaskSMT;
    \wp::proof MaskBits32: proof_abs_mask_shift;
*/
/*@ ghost
/@ requires 0<=u<4294967296; terminates \true; assigns \nothing;
    ensures (u&2147483647)==(((uint32_t)(u<<1))>>1); @/
void proof_abs_mask_shift(uint32_t u) {}

/@ requires 0<=u<4294967296; terminates \true; assigns \nothing;
    ensures (((uint32_t)(u<<1))>>1)==(u<2147483648?u:u-2147483648); @/
void proof_abs_shift_arithmetic(uint32_t u) {}

/@ requires 0<=u<4294967296; terminates \true; assigns \nothing;
    ensures (u&2147483647)==(u<2147483648?u:u-2147483648); @/
void proof_abs_mask_arithmetic(uint32_t u) {
  proof_abs_mask_shift(u);
  proof_abs_shift_arithmetic(u);
}
*/


/*@ terminates \true; assigns \nothing;
    ensures \result==(u & 0x7fffffff);
 */
uint32_t wl_abs_word(uint32_t u) {
  /*@ ghost proof_abs_mask_arithmetic(u); */
  if (u>=UINT32_C(0x80000000)) return u-UINT32_C(0x80000000);
  return u;
}

/*@ requires \valid_read(p+(0..3));
    terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==wl_raw{Pre}(p,j); */
float32x4_t vld1q_f32(const float *p) {
  float32x4_t r={0};
  /*@ loop invariant 0<=i<=4;
      loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==wl_raw{Pre}(p,j);
      loop assigns i,r; loop variant 4-i; */
  for (size_t i=0;i<4;i++) r.lane[i]=wl_load_word(p,i);
  return r;
}

/*@ requires vl<=32; requires \valid_read(p+(0..vl-1));
    terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==wl_raw{Pre}(p,j);
    ensures \forall integer j; vl<=j<32 ==> \result.lane[j]==0; */
vfloat32m8_t __riscv_vle32_v_f32m8(const float *p,size_t vl) {
  vfloat32m8_t r={0};
  /*@ loop invariant 0<=i<=vl;
      loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==wl_raw{Pre}(p,j);
      loop invariant \forall integer j; i<=j<32 ==> r.lane[j]==0;
      loop assigns i,r; loop variant vl-i; */
  for (size_t i=0;i<vl;i++) r.lane[i]=wl_load_word(p,i);
  return r;
}

/*@ terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==a.lane[j]; */
uint32x4_t vreinterpretq_u32_f32(float32x4_t a) {
  uint32x4_t r={0};
  /*@ loop invariant 0<=i<=4;
      loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==a.lane[j];
      loop assigns i,r; loop variant 4-i; */
  for (size_t i=0;i<4;i++) r.lane[i]=a.lane[i];
  return r;
}

/*@ terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==a.lane[j]; */
float32x4_t vreinterpretq_f32_u32(uint32x4_t a) {
  float32x4_t r={0};
  /*@ loop invariant 0<=i<=4;
      loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==a.lane[j];
      loop assigns i,r; loop variant 4-i; */
  for (size_t i=0;i<4;i++) r.lane[i]=a.lane[i];
  return r;
}

/*@ terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<32 ==> \result.lane[j]==a.lane[j]; */
vuint32m8_t __riscv_vreinterpret_v_f32m8_u32m8(vfloat32m8_t a) {
  vuint32m8_t r={0};
  /*@ loop invariant 0<=i<=32;
      loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==a.lane[j];
      loop assigns i,r; loop variant 32-i; */
  for (size_t i=0;i<32;i++) r.lane[i]=a.lane[i];
  return r;
}

/*@ terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<32 ==> \result.lane[j]==a.lane[j]; */
vfloat32m8_t __riscv_vreinterpret_v_u32m8_f32m8(vuint32m8_t a) {
  vfloat32m8_t r={0};
  /*@ loop invariant 0<=i<=32;
      loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==a.lane[j];
      loop assigns i,r; loop variant 32-i; */
  for (size_t i=0;i<32;i++) r.lane[i]=a.lane[i];
  return r;
}

/*@ terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==(a.lane[j]&0x7fffffff); */
float32x4_t vabsq_f32(float32x4_t a) {
  float32x4_t r={0};
  /*@ loop invariant 0<=i<=4;
      loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(a.lane[j]&0x7fffffff);
      loop assigns i,r; loop variant 4-i; */
  for (size_t i=0;i<4;i++) r.lane[i]=wl_abs_word(a.lane[i]);
  return r;
}

/*@ requires vl<=32; terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==(a.lane[j]&0x7fffffff);
    ensures \forall integer j; vl<=j<32 ==> \result.lane[j]==0; */
vfloat32m8_t __riscv_vfabs_v_f32m8(vfloat32m8_t a,size_t vl) {
  vfloat32m8_t r={0};
  /*@ loop invariant 0<=i<=vl;
      loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(a.lane[j]&0x7fffffff);
      loop invariant \forall integer j; i<=j<32 ==> r.lane[j]==0;
      loop assigns i,r; loop variant vl-i; */
  for (size_t i=0;i<vl;i++) r.lane[i]=wl_abs_word(a.lane[i]);
  return r;
}

/*@ requires \valid_read(p+(0..3)); terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==wl_raw{Pre}(p,j); */
uint32x4_t wl_neon_connection(const float *p) {
  float32x4_t a=vld1q_f32(p);
  uint32x4_t w=vreinterpretq_u32_f32(a);
  float32x4_t b=vreinterpretq_f32_u32(w);
  return vreinterpretq_u32_f32(b);
}

/*@ requires vl<=32; requires \valid_read(p+(0..vl-1));
    terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==wl_raw{Pre}(p,j); */
vuint32m8_t wl_rvv_connection(const float *p,size_t vl) {
  vfloat32m8_t a=__riscv_vle32_v_f32m8(p,vl);
  vuint32m8_t w=__riscv_vreinterpret_v_f32m8_u32m8(a);
  vfloat32m8_t b=__riscv_vreinterpret_v_u32m8_f32m8(w);
  return __riscv_vreinterpret_v_f32m8_u32m8(b);
}

/*@ terminates \true; assigns \nothing;
    ensures \result==0xffc12345; */
uint32_t control_raw_nan_sign(void) {
  float32x4_t a={{UINT32_C(0xffc12345),0,0,0}};
  return vreinterpretq_u32_f32(a).lane[0];
}

/*@ terminates \true; assigns \nothing;
    ensures \result==0xffc12345; */
uint32_t control_raw_load_nan_sign(void) {
  const uint32_t raw[4]={UINT32_C(0xffc12345),0,0,0};
  float input[4];
  memcpy(input,raw,sizeof input);
  uint32x4_t out=wl_neon_connection(input);
  return out.lane[0];
}

/*@ ghost
/@ requires !\is_NaN(x); terminates \true; assigns \nothing;
    ensures wl_same(from_repr32(repr32(x)),x); @/
void proof_nonnan_encode_observation(float x) {}

/@ terminates \true; assigns \nothing;
    ensures wl_same(from_repr32(wl_encode(x)),x); @/
void proof_encode_observation(float x) {
  if (x!=x) {
    /@ assert nan_branch: \is_NaN(x); @/
    /@ assert canonical_word: wl_encode(x)==0x7fc00000; @/
    /@ assert canonical_nan: \is_NaN(from_repr32(0x7fc00000)); @/
  } else {
    /@ assert nonnan_branch: !\is_NaN(x); @/
    proof_nonnan_encode_observation(x);
    /@ assert native_word: wl_encode(x)==repr32(x); @/
  }
}

/@ requires wl_same(x,from_repr32(u)); terminates \true; assigns \nothing;
    ensures wl_same(fc_ieee_fabs32(x),fc_ieee_fabs32(from_repr32(u))); @/
void proof_abs_congruence(uint32_t u,float x) {}

/@ requires wl_same(x,from_repr32(u));
    requires wl_same(y,fc_ieee_fabs32(x)); requires r==wl_encode(y);
    terminates \true; assigns \nothing;
    ensures wl_same(from_repr32(r),fc_ieee_fabs32(from_repr32(u))); @/
void proof_abs_encode_connection(uint32_t u,float x,float y,uint32_t r) {
  proof_abs_congruence(u,x);
  proof_encode_observation(y);
}
*/

/*@ terminates \true; assigns \nothing;
    ensures wl_same(\result,fc_ieee_fabs32(x)); */
float wl_abs_value(float x) { return fabsf(x); }

/*@ terminates \true; assigns \nothing;
    ensures wl_same(from_repr32(\result),fc_ieee_fabs32(from_repr32(u))); */
uint32_t wl_abs_encode_word(uint32_t u) {
  float x=wl_decode(u);
  float y=wl_abs_value(x);
  uint32_t r=wl_encode_value(y);
  /*@ ghost proof_abs_encode_connection(u,x,y,r); */
  return r;
}

/*@ \wp::strategy StoreSMT: \prover("z3","cvc5",30);
    \wp::strategy StoreAddress:
      \tactic("Wp.unfold",\ingoal(shift_uint32(P,I)),\children(StoreAddress)),
      \tactic("Wp.unfold",\incontext(shift_uint32(P,I)),\children(StoreAddress)),StoreSMT;
    \wp::proof StoreAddress: wl_store_three;
*/
/*@ requires \valid(out+(0..2));
    terminates \true; assigns out[0..2];
    ensures out[0]==a; ensures out[1]==b; ensures out[2]==c; */
void wl_store_three(uint32_t *out,uint32_t a,uint32_t b,uint32_t c) {
  /*@ assert sep01: \separated(out,out+1); */
  /*@ assert sep02: \separated(out,out+2); */
  /*@ assert sep12: \separated(out+1,out+2); */
  out[0]=a;
  /*@ assert same_address0: out[0]==a; */
  out[1]=b;
  /*@ assert same_address1: out[1]==b; */
  /*@ assert frame0_after1: out[0]==a; */
  out[2]=c;
  /*@ assert same_address2: out[2]==c; */
  /*@ assert frame0_after2: out[0]==a; */
  /*@ assert frame1_after2: out[1]==b; */
}

/*@ requires \valid(out+(0..2));
    terminates \true; assigns out[0..2];
    ensures out[0]==u;
    ensures out[1]==(u&0x7fffffff);
    ensures wl_same(from_repr32(out[2]),fc_ieee_fabs32(from_repr32(u))); */
void wl_abs_word_pipeline(uint32_t u,uint32_t *out) {
  uint32_t mask=wl_abs_word(u);
  uint32_t encoded=wl_abs_encode_word(u);
  wl_store_three(out,u,mask,encoded);
}

/*@ requires \valid_read(input); requires \valid(out+(0..2));
    requires \separated(input,out+(0..2));
    terminates \true; assigns out[0..2];
    ensures out[0]==wl_raw{Pre}(input,0);
    ensures out[1]==(wl_raw{Pre}(input,0)&0x7fffffff);
    ensures wl_same(from_repr32(out[2]),
                   fc_ieee_fabs32(from_repr32(wl_raw{Pre}(input,0)))); */
void wl_abs_load_store(const float *input,uint32_t *out) {
  uint32_t raw=wl_load_word(input,0);
  wl_abs_word_pipeline(raw,out);
}

/*@ terminates \true; assigns \nothing;
    ensures \result==0x80000000; */
uint32_t control_pipeline_negative_zero(void) {
  uint32_t out[3];
  wl_abs_word_pipeline(UINT32_C(0x80000000),out);
  /*@ assert cleared_zero: out[1]==0; */
  /*@ assert positive_zero: \sign(from_repr32(out[2]))==\Positive; */
  return out[0];
}

/*@ terminates \true; assigns \nothing;
    ensures \result==0xffc12345; */
uint32_t control_pipeline_nan_sign(void) {
  uint32_t out[3];
  wl_abs_word_pipeline(UINT32_C(0xffc12345),out);
  /*@ assert masked_nan: out[1]==0x7fc12345; */
  /*@ assert native_nan: \is_NaN(from_repr32(out[2])); */
  return out[0];
}

/*@ terminates \true; assigns \nothing;
    ensures \result==0xffc12345; */
uint32_t control_pipeline_byte_load(void) {
  const uint32_t raw=UINT32_C(0xffc12345);
  float input; memcpy(&input,&raw,sizeof input);
  uint32_t out[3];
  wl_abs_load_store(&input,out);
  return out[0];
}

/*@ terminates \true; assigns \nothing; ensures \false; */
void wrong_false(void) {}

/*@ terminates \true; assigns \nothing;
    ensures \result==0xffc12345; */
uint32_t wrong_nan_inverse(void) {
  return wl_encode_value(wl_decode(UINT32_C(0xffc12345)));
}

