#include "shim.h"
/*@
  requires \valid(p+(0..4-1));
  terminates \true;
  assigns p[0..4-1];
  ensures \forall integer j; 0<=j<4 ==> p[j]==a.lane[j];
*/
void vst1_u16(uint16_t *p, uint16x4_t a) { /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> p[j]==a.lane[j];
  loop assigns i,p[0..4-1];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++)p[i]=a.lane[i]; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==(uint16_t)(a.lane[j]+b.lane[j]);
*/
uint16x4_t vadd_u16(uint16x4_t a, uint16x4_t b) { uint16x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)(a.lane[j]+b.lane[j]);
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=a.lane[i]+b.lane[i]; return r; }
/*@
  requires 0<=n<4;
  requires \valid((uint16_t*)p);
  terminates \true;
  assigns ((unsigned char*)p)[0..1];
  ensures \forall integer j; 0<=j<2 ==> ((unsigned char*)p)[j]==(unsigned char)(a.lane[n]>>(8*j));
*/
void vst1_lane_u16(void *p,uint16x4_t a,int n) { unsigned char *q=p; uint16_t x=a.lane[n]; /*@ loop invariant 0<=i<=2; loop invariant \forall integer j; 0<=j<i ==> q[j]==(unsigned char)(x>>(8*j)); loop assigns i,q[0..1]; loop variant 2-i; */ for(size_t i=0;i<2;i++)q[i]=(unsigned char)(x>>(8*i)); }
/*@
  requires 0<=n<=4;
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==(uint16_t)(j+(size_t)n<4?a.lane[j+n]:b.lane[j+n-4]);
*/
uint16x4_t vext_u16(uint16x4_t a,uint16x4_t b,int n) { uint16x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)(j+(size_t)n<4?a.lane[j+n]:b.lane[j+n-4]);
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=i+(size_t)n<4?a.lane[i+n]:b.lane[i+n-4]; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==(uint16_t)(a.lane[j]&b.lane[j]);
*/
uint16x4_t vand_u16(uint16x4_t a,uint16x4_t b) { uint16x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)(a.lane[j]&b.lane[j]);
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=a.lane[i]&b.lane[i]; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==(uint16_t)(a.lane[j]|b.lane[j]);
*/
uint16x4_t vorr_u16(uint16x4_t a,uint16x4_t b) { uint16x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)(a.lane[j]|b.lane[j]);
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=a.lane[i]|b.lane[i]; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<8 ==> \result.lane[j]==(uint16_t)(x);
*/
uint16x8_t vdupq_n_u16(uint16_t x) { uint16x8_t r = {0}; /*@
  loop invariant 0<=i<=8;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)(x);
  loop assigns i,r.lane[0..7];
  loop variant 8-i;
*/
for(size_t i=0;i<8;i++) r.lane[i]=x; return r; }
/*@
  requires \valid(p+(0..8-1));
  terminates \true;
  assigns p[0..8-1];
  ensures \forall integer j; 0<=j<8 ==> p[j]==a.lane[j];
*/
void vst1q_u16(uint16_t *p, uint16x8_t a) { /*@
  loop invariant 0<=i<=8;
  loop invariant \forall integer j; 0<=j<i ==> p[j]==a.lane[j];
  loop assigns i,p[0..8-1];
  loop variant 8-i;
*/
for(size_t i=0;i<8;i++)p[i]=a.lane[i]; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<8 ==> \result.lane[j]==(uint16_t)(a.lane[j]+b.lane[j]);
*/
uint16x8_t vaddq_u16(uint16x8_t a, uint16x8_t b) { uint16x8_t r = {0}; /*@
  loop invariant 0<=i<=8;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)(a.lane[j]+b.lane[j]);
  loop assigns i,r.lane[0..7];
  loop variant 8-i;
*/
for(size_t i=0;i<8;i++) r.lane[i]=a.lane[i]+b.lane[i]; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==(uint16_t)(a.lane[j]);
*/
uint16x4_t vget_low_u16(uint16x8_t a) { uint16x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)(a.lane[j]);
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=a.lane[i]; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<8 ==> \result.lane[j]==(uint16_t)(j<4?a.lane[j]:b.lane[j-4]);
*/
uint16x8_t vcombine_u16(uint16x4_t a,uint16x4_t b) { uint16x8_t r = {0}; /*@
  loop invariant 0<=i<=8;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)(j<4?a.lane[j]:b.lane[j-4]);
  loop assigns i,r.lane[0..7];
  loop variant 8-i;
*/
for(size_t i=0;i<8;i++) r.lane[i]=i<4?a.lane[i]:b.lane[i-4]; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<8 ==> \result.lane[j]==(uint16_t)(a.lane[j]&b.lane[j]);
*/
uint16x8_t vandq_u16(uint16x8_t a,uint16x8_t b) { uint16x8_t r = {0}; /*@
  loop invariant 0<=i<=8;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)(a.lane[j]&b.lane[j]);
  loop assigns i,r.lane[0..7];
  loop variant 8-i;
*/
for(size_t i=0;i<8;i++) r.lane[i]=a.lane[i]&b.lane[i]; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<8 ==> \result.lane[j]==(uint16_t)(a.lane[j]|b.lane[j]);
*/
uint16x8_t vorrq_u16(uint16x8_t a,uint16x8_t b) { uint16x8_t r = {0}; /*@
  loop invariant 0<=i<=8;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)(a.lane[j]|b.lane[j]);
  loop assigns i,r.lane[0..7];
  loop variant 8-i;
*/
for(size_t i=0;i<8;i++) r.lane[i]=a.lane[i]|b.lane[i]; return r; }
/*@
  requires 0<=n<2;
  requires \valid((uint16_t*)p+(0..1));
  terminates \true;
  assigns ((unsigned char*)p)[0..3];
  ensures \forall integer j; 0<=j<4 ==> ((unsigned char*)p)[j]==(unsigned char)(a.lane[n]>>(8*j));
*/
void vst1_lane_u32(void *p,uint32x2_t a,int n) { unsigned char *q=p; uint32_t x=a.lane[n]; /*@ loop invariant 0<=i<=4; loop invariant \forall integer j; 0<=j<i ==> q[j]==(unsigned char)(x>>(8*j)); loop assigns i,q[0..3]; loop variant 4-i; */ for(size_t i=0;i<4;i++)q[i]=(unsigned char)(x>>(8*i)); }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==(uint32_t)(x);
*/
uint32x4_t vdupq_n_u32(uint32_t x) { uint32x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint32_t)(x);
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=x; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==(uint32_t)(a.lane[j]+b.lane[j]);
*/
uint32x4_t vaddq_u32(uint32x4_t a, uint32x4_t b) { uint32x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint32_t)(a.lane[j]+b.lane[j]);
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=a.lane[i]+b.lane[i]; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==(uint32_t)(a.lane[j]>b.lane[j]?a.lane[j]:b.lane[j]);
*/
uint32x4_t vmaxq_u32(uint32x4_t a, uint32x4_t b) { uint32x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint32_t)(a.lane[j]>b.lane[j]?a.lane[j]:b.lane[j]);
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=a.lane[i]>b.lane[i]?a.lane[i]:b.lane[i]; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==(uint32_t)(a.lane[j]&b.lane[j]);
*/
uint32x4_t vandq_u32(uint32x4_t a,uint32x4_t b) { uint32x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint32_t)(a.lane[j]&b.lane[j]);
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=a.lane[i]&b.lane[i]; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> same_float(\result.lane[j],x);
  ensures \forall integer j; 0<=j<4 ==> L_bits32(\result.lane[j])==L_bits32(x);
*/
float32x4_t vdupq_n_f32(float x) { float32x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> same_float(r.lane[j],x);
  loop invariant \forall integer j; 0<=j<i ==> L_bits32(r.lane[j])==L_bits32(x);
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=x; return r; }
/*@
  requires \valid_read(p+(0..4-1));
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> same_float(\result.lane[j],p[j]);
  ensures \forall integer j; 0<=j<4 ==> L_bits32(\result.lane[j])==L_bits32(p[j]);
  ensures \forall integer j; 0<=j<4 ==> L_bits32(L_fabsf(\result.lane[j]))==L_bits32(L_fabsf(p[j]));
*/
float32x4_t vld1q_f32(const float *p) { float32x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> same_float(r.lane[j],p[j]);
  loop invariant \forall integer j; 0<=j<i ==> L_bits32(r.lane[j])==L_bits32(p[j]);
  loop invariant \forall integer j; 0<=j<i ==> L_bits32(L_fabsf(r.lane[j]))==L_bits32(L_fabsf(p[j]));
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=p[i]; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> same_float(\result.lane[j],\add_float(a.lane[j],b.lane[j]));
  ensures \forall integer j; 0<=j<4 ==> L_bits32(\result.lane[j])==L_bits32(\add_float(a.lane[j],b.lane[j]));
*/
float32x4_t vaddq_f32(float32x4_t a, float32x4_t b) { float32x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> same_float(r.lane[j],\add_float(a.lane[j],b.lane[j]));
  loop invariant \forall integer j; 0<=j<i ==> L_bits32(r.lane[j])==L_bits32(\add_float(a.lane[j],b.lane[j]));
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=a.lane[i]+b.lane[i]; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> same_float(\result.lane[j],\mul_float(a.lane[j],b.lane[j]));
  ensures \forall integer j; 0<=j<4 ==> L_bits32(\result.lane[j])==L_bits32(\mul_float(a.lane[j],b.lane[j]));
*/
float32x4_t vmulq_f32(float32x4_t a, float32x4_t b) { float32x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> same_float(r.lane[j],\mul_float(a.lane[j],b.lane[j]));
  loop invariant \forall integer j; 0<=j<i ==> L_bits32(r.lane[j])==L_bits32(\mul_float(a.lane[j],b.lane[j]));
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=a.lane[i]*b.lane[i]; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \result.lane[0]==(uint32_t)(a.lane[0]|((uint32_t)a.lane[1]<<16));
  ensures \result.lane[1]==(uint32_t)(a.lane[2]|((uint32_t)a.lane[3]<<16));
*/
uint32x2_t vreinterpret_u32_u16(uint16x4_t a) { uint32x2_t r; memcpy(&r,&a,sizeof r); return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==L_bits32(a.lane[j]);
*/
uint32x4_t vreinterpretq_u32_f32(float32x4_t a) { uint32x4_t r; memcpy(&r,&a,sizeof r); return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> same_float(\result.lane[j],L_f32of(a.lane[j]));
  ensures \forall integer j; 0<=j<4 ==> L_bits32(\result.lane[j])==L_bits32(L_f32of(a.lane[j]));
*/
float32x4_t vreinterpretq_f32_u32(uint32x4_t a) { float32x4_t r; memcpy(&r,&a,sizeof r); return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> same_float(\result.lane[j],L_fabsf(a.lane[j]));
  ensures \forall integer j; 0<=j<4 ==> L_bits32(\result.lane[j])==L_bits32(L_fabsf(a.lane[j]));
*/
float32x4_t vabsq_f32(float32x4_t a) { float32x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> same_float(r.lane[j],L_fabsf(a.lane[j]));
  loop invariant \forall integer j; 0<=j<i ==> L_bits32(r.lane[j])==L_bits32(L_fabsf(a.lane[j]));
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=fabsf(a.lane[i]); return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==(uint32_t)(a.lane[j]>b.lane[j]?UINT32_MAX:0);
*/
uint32x4_t vcgtq_u32(uint32x4_t a,uint32x4_t b) { uint32x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint32_t)(a.lane[j]>b.lane[j]?UINT32_MAX:0);
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=a.lane[i]>b.lane[i]?UINT32_MAX:0; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==(uint16_t)((uint16_t)a.lane[j]);
*/
uint16x4_t vmovn_u32(uint32x4_t a) { uint16x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)((uint16_t)a.lane[j]);
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=(uint16_t)a.lane[i]; return r; }
/*@
  requires 0<=n<32;
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==(uint16_t)((uint16_t)(a.lane[j]>>n));
*/
uint16x4_t vshrn_n_u32(uint32x4_t a,int n) { uint16x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)((uint16_t)(a.lane[j]>>n));
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=(uint16_t)(a.lane[i]>>n); return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==(uint16_t)((a.lane[j]&m.lane[j])|(b.lane[j]&~m.lane[j]));
*/
uint16x4_t vbsl_u16(uint16x4_t m,uint16x4_t a,uint16x4_t b) { uint16x4_t r = {0}; /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)((a.lane[j]&m.lane[j])|(b.lane[j]&~m.lane[j]));
  loop assigns i,r.lane[0..3];
  loop variant 4-i;
*/
for(size_t i=0;i<4;i++) r.lane[i]=(a.lane[i]&m.lane[i])|(b.lane[i]&~m.lane[i]); return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<8 ==> \result.lane[j]==(uint16_t)((a.lane[j]&m.lane[j])|(b.lane[j]&~m.lane[j]));
*/
uint16x8_t vbslq_u16(uint16x8_t m,uint16x8_t a,uint16x8_t b) { uint16x8_t r = {0}; /*@
  loop invariant 0<=i<=8;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)((a.lane[j]&m.lane[j])|(b.lane[j]&~m.lane[j]));
  loop assigns i,r.lane[0..7];
  loop variant 8-i;
*/
for(size_t i=0;i<8;i++) r.lane[i]=(a.lane[i]&m.lane[i])|(b.lane[i]&~m.lane[i]); return r; }
/*@
  requires vl<=32;
  requires \valid(p+(0..vl-1));
  terminates \true;
  assigns p[0..vl-1];
  ensures \forall integer j; 0<=j<vl ==> p[j]==a.lane[j];
*/
void __riscv_vse16_v_u16m4(uint16_t *p,vuint16m4_t a,size_t vl) { /*@
  loop invariant 0<=i<=vl;
  loop invariant \forall integer j; 0<=j<i ==> p[j]==a.lane[j];
  loop assigns i,p[0..vl-1];
  loop variant vl-i;
*/
for(size_t i=0;i<vl;i++)p[i]=a.lane[i]; }
/*@
  requires vl<=32;
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==(uint16_t)(a.lane[j]+b.lane[j]);
*/
vuint16m4_t __riscv_vadd_vv_u16m4(vuint16m4_t a,vuint16m4_t b,size_t vl) { vuint16m4_t r = {0}; /*@
  loop invariant 0<=i<=vl;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)(a.lane[j]+b.lane[j]);
  loop assigns i,r.lane[0..31];
  loop variant vl-i;
*/
for(size_t i=0;i<vl;i++) r.lane[i]=a.lane[i]+b.lane[i]; return r; }
/*@
  requires vl<=32;
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==(uint16_t)(a.lane[j]&b);
*/
vuint16m4_t __riscv_vand_vx_u16m4(vuint16m4_t a,uint16_t b,size_t vl) { vuint16m4_t r = {0}; /*@
  loop invariant 0<=i<=vl;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)(a.lane[j]&b);
  loop assigns i,r.lane[0..31];
  loop variant vl-i;
*/
for(size_t i=0;i<vl;i++) r.lane[i]=a.lane[i]&b; return r; }
/*@
  requires vl<=32;
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==(uint16_t)(a.lane[j]|b.lane[j]);
*/
vuint16m4_t __riscv_vor_vv_u16m4(vuint16m4_t a,vuint16m4_t b,size_t vl) { vuint16m4_t r = {0}; /*@
  loop invariant 0<=i<=vl;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)(a.lane[j]|b.lane[j]);
  loop assigns i,r.lane[0..31];
  loop variant vl-i;
*/
for(size_t i=0;i<vl;i++) r.lane[i]=a.lane[i]|b.lane[i]; return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \result==(n<32?n:32);
*/
size_t __riscv_vsetvl_e32m8(size_t n) { return n<32?n:32; }
/*@
  requires vl<=32;
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==(uint32_t)(a.lane[j]+b);
*/
vuint32m8_t __riscv_vadd_vx_u32m8(vuint32m8_t a,uint32_t b,size_t vl) { vuint32m8_t r = {0}; /*@
  loop invariant 0<=i<=vl;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint32_t)(a.lane[j]+b);
  loop assigns i,r.lane[0..31];
  loop variant vl-i;
*/
for(size_t i=0;i<vl;i++) r.lane[i]=a.lane[i]+b; return r; }
/*@
  requires vl<=32;
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==(uint32_t)(a.lane[j]&b);
*/
vuint32m8_t __riscv_vand_vx_u32m8(vuint32m8_t a,uint32_t b,size_t vl) { vuint32m8_t r = {0}; /*@
  loop invariant 0<=i<=vl;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint32_t)(a.lane[j]&b);
  loop assigns i,r.lane[0..31];
  loop variant vl-i;
*/
for(size_t i=0;i<vl;i++) r.lane[i]=a.lane[i]&b; return r; }
/*@
  requires vl<=32;
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==(uint32_t)(a.lane[j]>b?a.lane[j]:b);
*/
vuint32m8_t __riscv_vmaxu_vx_u32m8(vuint32m8_t a,uint32_t b,size_t vl) { vuint32m8_t r = {0}; /*@
  loop invariant 0<=i<=vl;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint32_t)(a.lane[j]>b?a.lane[j]:b);
  loop assigns i,r.lane[0..31];
  loop variant vl-i;
*/
for(size_t i=0;i<vl;i++) r.lane[i]=a.lane[i]>b?a.lane[i]:b; return r; }
/*@
  requires vl<=32;
  requires \valid_read(p+(0..vl-1));
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<vl ==> same_float(\result.lane[j],p[j]);
  ensures \forall integer j; 0<=j<vl ==> L_bits32(\result.lane[j])==L_bits32(p[j]);
  ensures \forall integer j; 0<=j<vl ==> L_bits32(L_fabsf(\result.lane[j]))==L_bits32(L_fabsf(p[j]));
*/
vfloat32m8_t __riscv_vle32_v_f32m8(const float *p,size_t vl) { vfloat32m8_t r = {0}; /*@
  loop invariant 0<=i<=vl;
  loop invariant \forall integer j; 0<=j<i ==> same_float(r.lane[j],p[j]);
  loop invariant \forall integer j; 0<=j<i ==> L_bits32(r.lane[j])==L_bits32(p[j]);
  loop invariant \forall integer j; 0<=j<i ==> L_bits32(L_fabsf(r.lane[j]))==L_bits32(L_fabsf(p[j]));
  loop assigns i,r.lane[0..31];
  loop variant vl-i;
*/
for(size_t i=0;i<vl;i++) r.lane[i]=p[i]; return r; }
/*@
  requires vl<=32;
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==(uint8_t)(a.lane[j]>b);
*/
vbool4_t __riscv_vmsgtu_vx_u32m8_b4(vuint32m8_t a,uint32_t b,size_t vl) { vbool4_t r = {0}; /*@
  loop invariant 0<=i<=vl;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint8_t)(a.lane[j]>b);
  loop assigns i,r.lane[0..31];
  loop variant vl-i;
*/
for(size_t i=0;i<vl;i++) r.lane[i]=a.lane[i]>b; return r; }
/*@
  requires vl<=32;
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==(uint16_t)(mask.lane[j]?b:a.lane[j]);
*/
vuint16m4_t __riscv_vmerge_vxm_u16m4(vuint16m4_t a,uint16_t b,vbool4_t mask,size_t vl) { vuint16m4_t r = {0}; /*@
  loop invariant 0<=i<=vl;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)(mask.lane[j]?b:a.lane[j]);
  loop assigns i,r.lane[0..31];
  loop variant vl-i;
*/
for(size_t i=0;i<vl;i++) r.lane[i]=mask.lane[i]?b:a.lane[i]; return r; }
/*@
  requires vl<=32;
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==(uint16_t)((uint16_t)(a.lane[j]>>(s&31)));
*/
vuint16m4_t __riscv_vnsrl_wx_u16m4(vuint32m8_t a,unsigned s,size_t vl) { vuint16m4_t r = {0}; /*@
  loop invariant 0<=i<=vl;
  loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==(uint16_t)((uint16_t)(a.lane[j]>>(s&31)));
  loop assigns i,r.lane[0..31];
  loop variant vl-i;
*/
for(size_t i=0;i<vl;i++) r.lane[i]=(uint16_t)(a.lane[i]>>(s&31)); return r; }
/*@
  requires vl<=32;
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<vl ==> same_float(\result.lane[j],\mul_float(a.lane[j],b));
  ensures \forall integer j; 0<=j<vl ==> L_bits32(\result.lane[j])==L_bits32(\mul_float(a.lane[j],b));
*/
vfloat32m8_t __riscv_vfmul_vf_f32m8(vfloat32m8_t a,float b,size_t vl) { vfloat32m8_t r = {0}; /*@
  loop invariant 0<=i<=vl;
  loop invariant \forall integer j; 0<=j<i ==> same_float(r.lane[j],\mul_float(a.lane[j],b));
  loop invariant \forall integer j; 0<=j<i ==> L_bits32(r.lane[j])==L_bits32(\mul_float(a.lane[j],b));
  loop assigns i,r.lane[0..31];
  loop variant vl-i;
*/
for(size_t i=0;i<vl;i++) r.lane[i]=a.lane[i]*b; return r; }
/*@
  requires vl<=32;
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<vl ==> same_float(\result.lane[j],\add_float(a.lane[j],b.lane[j]));
  ensures \forall integer j; 0<=j<vl ==> L_bits32(\result.lane[j])==L_bits32(\add_float(a.lane[j],b.lane[j]));
*/
vfloat32m8_t __riscv_vfadd_vv_f32m8(vfloat32m8_t a,vfloat32m8_t b,size_t vl) { vfloat32m8_t r = {0}; /*@
  loop invariant 0<=i<=vl;
  loop invariant \forall integer j; 0<=j<i ==> same_float(r.lane[j],\add_float(a.lane[j],b.lane[j]));
  loop invariant \forall integer j; 0<=j<i ==> L_bits32(r.lane[j])==L_bits32(\add_float(a.lane[j],b.lane[j]));
  loop assigns i,r.lane[0..31];
  loop variant vl-i;
*/
for(size_t i=0;i<vl;i++) r.lane[i]=a.lane[i]+b.lane[i]; return r; }
/*@
  requires vl<=32;
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<vl ==> same_float(\result.lane[j],L_fabsf(a.lane[j]));
  ensures \forall integer j; 0<=j<vl ==> L_bits32(\result.lane[j])==L_bits32(L_fabsf(a.lane[j]));
*/
vfloat32m8_t __riscv_vfabs_v_f32m8(vfloat32m8_t a,size_t vl) { vfloat32m8_t r = {0}; /*@
  loop invariant 0<=i<=vl;
  loop invariant \forall integer j; 0<=j<i ==> same_float(r.lane[j],L_fabsf(a.lane[j]));
  loop invariant \forall integer j; 0<=j<i ==> L_bits32(r.lane[j])==L_bits32(L_fabsf(a.lane[j]));
  loop assigns i,r.lane[0..31];
  loop variant vl-i;
*/
for(size_t i=0;i<vl;i++) r.lane[i]=fabsf(a.lane[i]); return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<32 ==> \result.lane[j]==L_bits32(a.lane[j]);
*/
vuint32m8_t __riscv_vreinterpret_v_f32m8_u32m8(vfloat32m8_t a) { vuint32m8_t r; memcpy(&r,&a,sizeof r); return r; }
/*@
  terminates \true;
  assigns \nothing;
  ensures \forall integer j; 0<=j<32 ==> same_float(\result.lane[j],L_f32of(a.lane[j]));
  ensures \forall integer j; 0<=j<32 ==> L_bits32(\result.lane[j])==L_bits32(L_f32of(a.lane[j]));
*/
vfloat32m8_t __riscv_vreinterpret_v_u32m8_f32m8(vuint32m8_t a) { vfloat32m8_t r; memcpy(&r,&a,sizeof r); return r; }
