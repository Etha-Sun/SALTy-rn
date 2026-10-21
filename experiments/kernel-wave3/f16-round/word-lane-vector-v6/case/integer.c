#include "shim.h"
/*@ ghost
/@ terminates \true; assigns \nothing;
    ensures u==(uint8_t)u+256*(uint8_t)(u>>8); @/
void proof_uint16_bytes(uint16_t u) {
  uint32_t lo16=(uint8_t)(u);
  uint32_t hi16=(uint8_t)((u)>>8);
  uint32_t top16=hi16<<8;
  /@ assert shifted_chain16: top16==(uint32_t)(((((((((hi16<<1)<<1)<<1)<<1)<<1)<<1)<<1)<<1)); @/
  /@ assert doubled_scale16: (uint32_t)(((((((((hi16<<1)<<1)<<1)<<1)<<1)<<1)<<1)<<1))==256*hi16; @/
  /@ assert scale_value16: top16==256*hi16; @/
  /@ assert bytes_disjoint16: (lo16&top16)==0; @/
  /@ assert bytes_join16: u==(lo16|top16); @/
}
/@ terminates \true; assigns \nothing;
    ensures (uint16_t)u==(uint8_t)u+256*(uint8_t)(u>>8);
    ensures (uint16_t)(u>>16)==(uint8_t)(u>>16)+256*(uint8_t)(u>>24); @/
void proof_uint32_half_bytes(uint32_t u) {
  uint32_t lolo=(uint8_t)(u);
  uint32_t hilo=(uint8_t)((u)>>8);
  uint32_t toplo=hilo<<8;
  /@ assert shifted_chainlo: toplo==(uint32_t)(((((((((hilo<<1)<<1)<<1)<<1)<<1)<<1)<<1)<<1)); @/
  /@ assert doubled_scalelo: (uint32_t)(((((((((hilo<<1)<<1)<<1)<<1)<<1)<<1)<<1)<<1))==256*hilo; @/
  /@ assert scale_valuelo: toplo==256*hilo; @/
  /@ assert bytes_disjointlo: (lolo&toplo)==0; @/
  /@ assert bytes_joinlo: (uint16_t)u==(lolo|toplo); @/

  uint32_t lohi=(uint8_t)((u>>16));
  uint32_t hihi=(uint8_t)(((u>>16))>>8);
  uint32_t tophi=hihi<<8;
  /@ assert shifted_chainhi: tophi==(uint32_t)(((((((((hihi<<1)<<1)<<1)<<1)<<1)<<1)<<1)<<1)); @/
  /@ assert doubled_scalehi: (uint32_t)(((((((((hihi<<1)<<1)<<1)<<1)<<1)<<1)<<1)<<1))==256*hihi; @/
  /@ assert scale_valuehi: tophi==256*hihi; @/
  /@ assert bytes_disjointhi: (lohi&tophi)==0; @/
  /@ assert bytes_joinhi: (uint16_t)(u>>16)==(lohi|tophi); @/
  /@ assert source_hi: hihi==(uint8_t)(u>>24); @/
}
*/
/*@ \wp::strategy IntStoreSMT: \prover("cvc5",30),\prover("z3",30);
    \wp::strategy HalfBytes16:
      \tactic("Wp.bitwised",\param("Wp.bitwised.range",32),\children(IntStoreSMT)),IntStoreSMT;
    \wp::strategy HalfBytes32:
      \tactic("Wp.bitwised",\param("Wp.bitwised.range",32),\children(IntStoreSMT)),IntStoreSMT;
    \wp::proof HalfBytes16: proof_uint16_bytes;
    \wp::proof HalfBytes32: proof_uint32_half_bytes;
*/
/*@
  requires \valid(p+(0..4-1));
  terminates \true;
  assigns p[0..4-1];
  ensures \forall integer j; 0<=j<4 ==> p[j]==a.lane[j];
*/
void vst1_u16(uint16_t *p, uint16x4_t a) { /*@
  loop invariant 0<=i<=4;
  loop invariant \forall integer j; 0<=j<i ==> p[j]==a.lane[j];
  loop assigns i,p[0..(i<4?i:4)-1];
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
  ensures halfword_observation: *((uint16_t*)p)==a.lane[n];
*/
void vst1_lane_u16(void *p,uint16x4_t a,int n) { unsigned char *q=p; uint16_t x=a.lane[n]; /*@ loop invariant 0<=i<=2; loop invariant \forall integer j; 0<=j<i ==> q[j]==(unsigned char)(x>>(8*j)); loop assigns i,q[0..(i<2?i:2)-1]; loop variant 2-i; */ for(size_t i=0;i<2;i++) /*@ assert shift_count_no_wrap: (size_t)(8*i)==8*(integer)i; */ q[i]=(unsigned char)(x>>(8*i)); 
  /*@ ghost proof_uint16_bytes(x); */
  /*@ assert stored_byte0: q[0]==(unsigned char)x; */
  /*@ assert stored_byte1: q[1]==(unsigned char)(x>>8); */
}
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
  loop assigns i,p[0..(i<8?i:8)-1];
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
  ensures low_half_observation: ((uint16_t*)p)[0]==(uint16_t)a.lane[n];
  ensures high_half_observation: ((uint16_t*)p)[1]==(uint16_t)(a.lane[n]>>16);
*/
void vst1_lane_u32(void *p,uint32x2_t a,int n) { unsigned char *q=p; uint32_t x=a.lane[n]; /*@ loop invariant 0<=i<=4; loop invariant \forall integer j; 0<=j<i ==> q[j]==(unsigned char)(x>>(8*j)); loop assigns i,q[0..(i<4?i:4)-1]; loop variant 4-i; */ for(size_t i=0;i<4;i++) /*@ assert shift_count_no_wrap: (size_t)(8*i)==8*(integer)i; */ q[i]=(unsigned char)(x>>(8*i)); 
  /*@ ghost proof_uint32_half_bytes(x); */
  /*@ assert stored_byte0: q[0]==(unsigned char)(x>>0); */
  /*@ assert stored_byte1: q[1]==(unsigned char)(x>>8); */
  /*@ assert stored_byte2: q[2]==(unsigned char)(x>>16); */
  /*@ assert stored_byte3: q[3]==(unsigned char)(x>>24); */
}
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
  ensures \result.lane[0]==(uint32_t)(a.lane[0]|((uint32_t)a.lane[1]<<16));
  ensures \result.lane[1]==(uint32_t)(a.lane[2]|((uint32_t)a.lane[3]<<16));
*/
uint32x2_t vreinterpret_u32_u16(uint16x4_t a) { uint32x2_t r; r.lane[0]=(uint32_t)a.lane[0]|((uint32_t)a.lane[1]<<16); r.lane[1]=(uint32_t)a.lane[2]|((uint32_t)a.lane[3]<<16); return r; }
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
  loop assigns i,p[0..(i<vl?i:vl)-1];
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

/*@ \wp::strategy IntStoreAddress:
      \tactic("Wp.unfold",\ingoal(shift_uint8(P,I)),\children(IntStoreAddress)),
      \tactic("Wp.unfold",\incontext(shift_uint8(P,I)),\children(IntStoreAddress)),
      \tactic("Wp.unfold",\ingoal(shift_uint16(P,I)),\children(IntStoreAddress)),
      \tactic("Wp.unfold",\incontext(shift_uint16(P,I)),\children(IntStoreAddress)),IntStoreSMT;
    \wp::strategy IntStoreFrame:
      \tactic("Wp.unfold",\incontext(separated(P,N,Q,K)),\children(IntStoreAddress)),IntStoreAddress;
    \wp::strategy IntStoreIncluded:
      \tactic("Wp.valid",\ingoal(included(P,N,Q,K)),\children(IntStoreAddress)),IntStoreFrame;
    \wp::strategy IntStorePoint:
      \tactic("Wp.cut",\ingoal(read_uint16(W,shift_uint16(P,J))),\ingoal(write_uint16(M,shift_uint16(P,I),V)),\param("case","CASES"),\param("clause",J==I),\children(IntStoreIncluded)),IntStoreIncluded;
    \wp::strategy IntStoreExit:
      \tactic("Wp.TacRewrite.Left",\ingoal(memcpy(M,P,U,P,2*I)),\incontext(E:I==V),\select(E),\children(IntStorePoint)),IntStorePoint;
    \wp::strategy IntStoreLoop:
      \tactic("Wp.cut",\ingoal(memcpy(M,P,U,P,2*I)),\incontext(I<=V),\incontext(V<=I),\param("clause",I==V),\children(IntStoreExit)),IntStorePoint;
    \wp::strategy ByteStorePoint:
      \tactic("Wp.cut",\ingoal(read_uint8(W,shift_uint8(P,J))),\ingoal(write_uint8(M,shift_uint8(P,I),V)),\param("case","CASES"),\param("clause",J==I),\children(IntStoreIncluded)),IntStoreIncluded;
    \wp::proof IntStoreLoop: vst1_u16,vst1q_u16,__riscv_vse16_v_u16m4;
    \wp::proof ByteStorePoint: vst1_lane_u16,vst1_lane_u32;
*/
