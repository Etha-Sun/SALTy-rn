#include "shim.h"

/* New implementation: vector float lanes carry raw uint32 words.
 * This file is not a proof patch for the original float-lane shim. */
/*@
 logic integer repr32(float x);
 logic float from_repr32(integer w);
 predicate wl_same(float a,float b)=
   (\eq_float(a,b)||(\is_NaN(a)&&\is_NaN(b))) &&
   ((\is_NaN(a)&&\is_NaN(b))||\sign(a)==\sign(b));
 logic integer wl_raw{L}(float *p,integer j)=
   (uint32_t)((unsigned char*)p)[4*j] |
   (uint32_t)((uint32_t)((unsigned char*)p)[4*j+1]<<8) |
   (uint32_t)((uint32_t)((unsigned char*)p)[4*j+2]<<16) |
   (uint32_t)((uint32_t)((unsigned char*)p)[4*j+3]<<24);
 logic integer wl_encode(float x)=\is_NaN(x)?0x7fc00000:repr32(x);
*/

/*@ requires j<32; requires \valid_read(p+j);
    terminates \true; assigns \nothing;
    ensures \result==wl_raw{Pre}(p,j); */
uint32_t wl_load_word(const float *p,size_t j) {
  const unsigned char *q=(const unsigned char*)p+4*j;
  return (uint32_t)q[0] | ((uint32_t)q[1]<<8) |
         ((uint32_t)q[2]<<16) | ((uint32_t)q[3]<<24);
}

/*@ terminates \true; assigns \nothing;
    ensures wl_same(\result,from_repr32(u)); */
float wl_decode(uint32_t u) {
  float x; memcpy(&x,&u,sizeof x); return x;
}

/*@ ghost
/@ requires !\is_NaN(from_repr32(u));
    terminates \true; assigns \nothing;
    ensures repr32(from_repr32(u))==u; @/
void wl_repr_decode_inverse(uint32_t u) {}

/@ requires wl_same(x,y); requires !\is_NaN(x);
    terminates \true; assigns \nothing;
    ensures repr32(x)==repr32(y); @/
void wl_repr_congruence(float x,float y) {}

/@ requires wl_same(x,from_repr32(u)); requires !\is_NaN(x);
    terminates \true; assigns \nothing;
    ensures repr32(x)==u; @/
void wl_nonnan_unique(uint32_t u,float x) {
  /@ assert nonnan_decode: !\is_NaN(from_repr32(u)); @/
  /@ assert repr_congruence: repr32(x)==repr32(from_repr32(u)); @/
  wl_repr_decode_inverse(u);
}
*/

/*@ terminates \true; assigns \nothing;
    ensures \result==wl_encode(x); */
uint32_t wl_encode_value(float x) {
  if (x!=x) return UINT32_C(0x7fc00000);
  uint32_t u; memcpy(&u,&x,sizeof u);
  /*@ assert encoded_bytes: u==*(uint32_t*)&x; */
  /*@ assert encoded_value: wl_same(x,from_repr32(u)); */
  /*@ ghost wl_nonnan_unique(u,x); */
  return u;
}

/*@ terminates \true; assigns \nothing;
    ensures \result==(\is_NaN(from_repr32(u))?0x7fc00000:u); */
uint32_t wl_roundtrip(uint32_t u) {
  float x=wl_decode(u);
  /*@ ghost if (x==x) wl_nonnan_unique(u,x); */
  return wl_encode_value(x);
}

/*@ terminates \true; assigns \nothing;
    ensures \result==(u & 0x7fffffff);
    ensures wl_same(from_repr32(\result),fc_ieee_fabs32(from_repr32(u))); */
uint32_t wl_abs_word(uint32_t u) {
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

/*@ terminates \true; assigns \nothing;
    ensures \result==0x80000000; */
uint32_t control_negative_zero(void) { return wl_roundtrip(UINT32_C(0x80000000)); }
/*@ terminates \true; assigns \nothing;
    ensures \result==0x7f800000; */
uint32_t control_positive_inf(void) { return wl_roundtrip(UINT32_C(0x7f800000)); }
/*@ terminates \true; assigns \nothing;
    ensures \result==0x7fc00000; */
uint32_t control_canonical_nan(void) { return wl_roundtrip(UINT32_C(0xffc12345)); }

/*@ terminates \true; assigns \nothing; ensures \false; */
void wrong_false(void) {}
/*@ terminates \true; assigns \nothing;
    ensures \result==0xffc12345; */
uint32_t wrong_nan_inverse(void) { return wl_roundtrip(UINT32_C(0xffc12345)); }
