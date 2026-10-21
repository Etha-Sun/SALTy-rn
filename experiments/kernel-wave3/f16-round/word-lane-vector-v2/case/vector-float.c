/* Private helpers of the new word-lane shim; original kernels use exactly these two scales. */
/*@ requires \eq_float(x,(float)5.192296858534828e33) || \eq_float(x,(float)7.7037197775489436e-34);
    terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<4 ==>
      \result.lane[j]==(\eq_float(x,(float)5.192296858534828e33)?0x77800000:0x08800000); */
float32x4_t vdupq_n_f32(float x) {
  uint32_t word=x==0x1.0p+112f?ar_dup_inf():ar_dup_zero();
  float32x4_t r={0};
  /*@ loop invariant 0<=i<=4;
      loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==word;
      loop assigns i,r; loop variant 4-i; */
  for(size_t i=0;i<4;i++)r.lane[i]=word;
  return r;
}

/*@ requires \forall integer j; 0<=j<4 ==> b.lane[j]==0x77800000 || b.lane[j]==0x08800000;
    terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==
      (b.lane[j]==0x77800000?ar_inf(a.lane[j]):ar_zero(a.lane[j])); */
float32x4_t vmulq_f32(float32x4_t a,float32x4_t b) {
  float32x4_t r={0};
  /*@ loop invariant 0<=i<=4;
      loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==
        (b.lane[j]==0x77800000?ar_inf(a.lane[j]):ar_zero(a.lane[j]));
      loop assigns i,r; loop variant 4-i; */
  for(size_t i=0;i<4;i++)
    r.lane[i]=b.lane[i]==0x77800000?ar_neon_mul_inf(a.lane[i]):ar_neon_mul_zero(a.lane[i]);
  return r;
}

/*@ terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==ar_add(a.lane[j],b.lane[j]); */
float32x4_t vaddq_f32(float32x4_t a,float32x4_t b) {
  float32x4_t r={0};
  /*@ loop invariant 0<=i<=4;
      loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==ar_add(a.lane[j],b.lane[j]);
      loop assigns i,r; loop variant 4-i; */
  for(size_t i=0;i<4;i++)r.lane[i]=ar_add_word(a.lane[i],b.lane[i]);
  return r;
}

/*@ requires vl<=32;
    requires \eq_float(b,(float)5.192296858534828e33) || \eq_float(b,(float)7.7037197775489436e-34);
    terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==
      (\eq_float(b,(float)5.192296858534828e33)?ar_inf(a.lane[j]):ar_zero(a.lane[j]));
    ensures \forall integer j; vl<=j<32 ==> \result.lane[j]==0; */
vfloat32m8_t __riscv_vfmul_vf_f32m8(vfloat32m8_t a,float b,size_t vl) {
  vfloat32m8_t r={0};
  /*@ loop invariant 0<=i<=vl;
      loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==
        (\eq_float(b,(float)5.192296858534828e33)?ar_inf(a.lane[j]):ar_zero(a.lane[j]));
      loop invariant \forall integer j; i<=j<32 ==> r.lane[j]==0;
      loop assigns i,r; loop variant vl-i; */
  for(size_t i=0;i<vl;i++)
    r.lane[i]=b==0x1.0p+112f?ar_rvv_mul_inf(a.lane[i]):ar_rvv_mul_zero(a.lane[i]);
  return r;
}

/*@ requires vl<=32; terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==ar_add(a.lane[j],b.lane[j]);
    ensures \forall integer j; vl<=j<32 ==> \result.lane[j]==0; */
vfloat32m8_t __riscv_vfadd_vv_f32m8(vfloat32m8_t a,vfloat32m8_t b,size_t vl) {
  vfloat32m8_t r={0};
  /*@ loop invariant 0<=i<=vl;
      loop invariant \forall integer j; 0<=j<i ==> r.lane[j]==ar_add(a.lane[j],b.lane[j]);
      loop invariant \forall integer j; i<=j<32 ==> r.lane[j]==0;
      loop assigns i,r; loop variant vl-i; */
  for(size_t i=0;i<vl;i++)r.lane[i]=ar_add_word(a.lane[i],b.lane[i]);
  return r;
}

/* Actual vector wrapper composition, not a scalar halfword adapter. */
/*@ terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<4 ==> \result.lane[j]==ar_chain(a.lane[j],bias.lane[j]); */
uint32x4_t vector_neon_chain(float32x4_t a,uint32x4_t bias) {
  float32x4_t x=vmulq_f32(a,vdupq_n_f32(0x1.0p+112f));
  x=vmulq_f32(x,vdupq_n_f32(0x1.0p-110f));
  x=vaddq_f32(x,vreinterpretq_f32_u32(bias));
  return vreinterpretq_u32_f32(x);
}
/*@ requires vl<=32; terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<vl ==> \result.lane[j]==ar_chain(a.lane[j],bias.lane[j]); */
vuint32m8_t vector_rvv_chain(vfloat32m8_t a,vuint32m8_t bias,size_t vl) {
  vfloat32m8_t x=__riscv_vfmul_vf_f32m8(a,0x1.0p+112f,vl);
  x=__riscv_vfmul_vf_f32m8(x,0x1.0p-110f,vl);
  x=__riscv_vfadd_vv_f32m8(x,__riscv_vreinterpret_v_u32m8_f32m8(bias),vl);
  return __riscv_vreinterpret_v_f32m8_u32m8(x);
}

/*@ \wp::strategy VectorChainSMT: \prover("z3","cvc5",30);
    \wp::strategy VectorChainDefinition:
      \tactic("Wp.unfold",\ingoal(L_ar_chain(U,B)),\children(VectorChainSMT)),VectorChainSMT;
    \wp::proof VectorChainDefinition: vector_neon_chain;
    \wp::proof VectorChainDefinition: vector_rvv_chain;
*/
