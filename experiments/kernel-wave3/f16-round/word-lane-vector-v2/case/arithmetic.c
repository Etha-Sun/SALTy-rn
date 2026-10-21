#include "prototype.c"

/* This is the new raw-word shim variant, not the old float-lane shim. */
/*@
 type arith_box = ArithBox(float);
 logic integer ar_inf(integer u)=wl_encode(\mul_float(from_repr32(u),(float)5.192296858534828e33));
 logic integer ar_zero(integer u)=wl_encode(\mul_float(from_repr32(u),(float)7.7037197775489436e-34));
 logic integer ar_add(integer u,integer v)=wl_encode(\add_float(from_repr32(u),from_repr32(v)));
 logic integer ar_chain(integer u,integer b)=ar_add(ar_zero(ar_inf(u)),b);
 logic integer ar_bias(integer u)=
   ((((uint32_t)(u+0x07800000))&0x7f800000)<0x40000000)
    ?0x40000000:(((uint32_t)(u+0x07800000))&0x7f800000);
 logic integer ar_emit(integer raw,integer f)=
   (uint16_t)((uint16_t)((raw>>16)&0x8000) |
    (((raw&0x7fffffff)>0x7f800000)?0x7e00:
     (uint16_t)((uint16_t)(f&0x0fff)+(uint16_t)((f>>13)&0x7c00))));
 logic integer ar_half(integer raw)=ar_emit(raw,ar_chain(raw&0x7fffffff,ar_bias(raw&0x7fffffff)));
*/

/*@ ghost
/@ requires wl_same(x,from_repr32(u));
    terminates \true; assigns \nothing;
    ensures ArithBox(x)==ArithBox(from_repr32(u)); @/
void proof_decode_native(uint32_t u,float x) {}
*/

/*@ terminates \true; assigns \nothing;
    ensures \result==0x77800000; */
uint32_t ar_dup_inf(void) { return wl_encode_value(0x1.0p+112f); }
/*@ terminates \true; assigns \nothing;
    ensures \result==0x08800000; */
uint32_t ar_dup_zero(void) { return wl_encode_value(0x1.0p-110f); }

/*@ terminates \true; assigns \nothing; ensures \result==ar_inf(u); */
uint32_t ar_rvv_mul_inf(uint32_t u) {
  float x=wl_decode(u);
  /*@ ghost proof_decode_native(u,x); */
  float z=x*0x1.0p+112f;
  return wl_encode_value(z);
}
/*@ terminates \true; assigns \nothing; ensures \result==ar_zero(u); */
uint32_t ar_rvv_mul_zero(uint32_t u) {
  float x=wl_decode(u);
  /*@ ghost proof_decode_native(u,x); */
  float z=x*0x1.0p-110f;
  return wl_encode_value(z);
}

/*@ terminates \true; assigns \nothing; ensures \result==ar_inf(u); */
uint32_t ar_neon_mul_inf(uint32_t u) {
  uint32_t word=ar_dup_inf();
  float x=wl_decode(u);
  float scale=wl_decode(word);
  /*@ ghost proof_decode_native(u,x); */
  /*@ ghost proof_decode_native(word,scale); */
  /*@ assert fixed_scale: ArithBox(scale)==ArithBox((float)5.192296858534828e33); */
  float z=x*scale;
  return wl_encode_value(z);
}
/*@ terminates \true; assigns \nothing; ensures \result==ar_zero(u); */
uint32_t ar_neon_mul_zero(uint32_t u) {
  uint32_t word=ar_dup_zero();
  float x=wl_decode(u);
  float scale=wl_decode(word);
  /*@ ghost proof_decode_native(u,x); */
  /*@ ghost proof_decode_native(word,scale); */
  /*@ assert fixed_scale: ArithBox(scale)==ArithBox((float)7.7037197775489436e-34); */
  float z=x*scale;
  return wl_encode_value(z);
}

/*@ terminates \true; assigns \nothing; ensures \result==ar_add(u,v); */
uint32_t ar_add_word(uint32_t u,uint32_t v) {
  float x=wl_decode(u);
  float y=wl_decode(v);
  /*@ ghost proof_decode_native(u,x); */
  /*@ ghost proof_decode_native(v,y); */
  float z=x+y;
  return wl_encode_value(z);
}

/*@ terminates \true; assigns \nothing; ensures \result==ar_chain(u,b); */
uint32_t ar_neon_chain(uint32_t u,uint32_t b) {
  return ar_add_word(ar_neon_mul_zero(ar_neon_mul_inf(u)),b);
}
/*@ terminates \true; assigns \nothing; ensures \result==ar_chain(u,b); */
uint32_t ar_rvv_chain(uint32_t u,uint32_t b) {
  return ar_add_word(ar_rvv_mul_zero(ar_rvv_mul_inf(u)),b);
}

/*@ terminates \true; assigns \nothing; ensures \result==ar_bias(u); */
uint32_t ar_make_bias(uint32_t u) {
  uint32_t b=(u+UINT32_C(0x07800000))&UINT32_C(0x7f800000);
  return b<UINT32_C(0x40000000)?UINT32_C(0x40000000):b;
}

/*@ terminates \true; assigns \nothing; ensures \result==ar_emit(raw,f); */
uint16_t ar_emit_halfword(uint32_t raw,uint32_t f) {
  uint16_t sign=(uint16_t)((raw>>16)&UINT32_C(0x8000));
  if ((raw&UINT32_C(0x7fffffff))>UINT32_C(0x7f800000))
    return (uint16_t)(UINT16_C(0x7e00)|sign);
  uint16_t mant=(uint16_t)(f&UINT32_C(0x0fff));
  uint16_t exp=(uint16_t)((f>>13)&UINT32_C(0x7c00));
  return (uint16_t)((uint16_t)(mant+exp)|sign);
}

/*@ terminates \true; assigns \nothing; ensures \result==ar_half(raw); */
uint16_t ar_neon_halfword(uint32_t raw) {
  uint32_t abs=wl_abs_word(raw);
  return ar_emit_halfword(raw,ar_neon_chain(abs,ar_make_bias(abs)));
}
/*@ terminates \true; assigns \nothing; ensures \result==ar_half(raw); */
uint16_t ar_rvv_halfword(uint32_t raw) {
  uint32_t abs=wl_abs_word(raw);
  return ar_emit_halfword(raw,ar_rvv_chain(abs,ar_make_bias(abs)));
}

/*@ terminates \true; assigns \nothing; ensures \result==1; */
int ar_halfword_equal(uint32_t raw) {
  return ar_neon_halfword(raw)==ar_rvv_halfword(raw);
}

/*@ requires \valid_read(input); requires \valid(left); requires \valid(right);
    requires \separated(input,left,right);
    terminates \true; assigns *left,*right;
    ensures *left==ar_half(wl_raw{Pre}(input,0));
    ensures *right==ar_half(wl_raw{Pre}(input,0));
    ensures *left==*right; */
void ar_load_halfword_pair(const float *input,uint16_t *left,uint16_t *right) {
  uint32_t raw=wl_load_word(input,0);
  uint16_t l=ar_neon_halfword(raw);
  uint16_t r=ar_rvv_halfword(raw);
  *left=l;
  *right=r;
}

/*@ ghost
/@ terminates \true; assigns \nothing;
    ensures ar_chain(0,0x40000000)==0x40000000; @/
void proof_ar_zero_constant(void) {}

/@ terminates \true; assigns \nothing;
    ensures ar_chain(0x7f800000,0x40000000)==0x7f800000; @/
void proof_ar_inf_constant(void) {}
*/

/*@ \wp::strategy ArPointLeaf: \prover("z3","cvc5",30);
    \wp::strategy ArPointBits:
      \tactic("Wp.bitwised",\param("Wp.bitwised.range",32),\children(ArPointLeaf)),ArPointLeaf;
    \wp::strategy ArPointGround:
      \tactic("Wp.unfold",\ingoal(L_ar_half(U)),\children(ArPointGround)),
      \tactic("Wp.unfold",\ingoal(L_ar_emit(U,F)),\children(ArPointGround)),
      \tactic("Wp.unfold",\ingoal(L_ar_bias(U)),\children(ArPointGround)),
      \tactic("Wp.unfold",\ingoal(L_ar_chain(U,B)),\children(ArPointGround)),
      \tactic("Wp.unfold",\ingoal(L_ar_inf(U)),\children(ArPointGround)),
      \tactic("Wp.unfold",\ingoal(L_ar_zero(U)),\children(ArPointGround)),
      \tactic("Wp.unfold",\ingoal(L_ar_add(U,V)),\children(ArPointGround)),
      \tactic("Wp.unfold",\ingoal(L_wl_encode(F)),\children(ArPointGround)),ArPointBits;
    \wp::strategy ArNativeGround:
      \tactic("Wp.unfold",\ingoal(L_ar_chain(U,B)),\children(ArNativeGround)),
      \tactic("Wp.unfold",\ingoal(L_ar_inf(U)),\children(ArNativeGround)),
      \tactic("Wp.unfold",\ingoal(L_ar_zero(U)),\children(ArNativeGround)),
      \tactic("Wp.unfold",\ingoal(L_ar_add(U,V)),\children(ArNativeGround)),
      \tactic("Wp.unfold",\ingoal(L_wl_encode(F)),\children(ArNativeGround)),ArPointLeaf;
    \wp::proof ArNativeGround: proof_ar_zero_constant;
    \wp::proof ArNativeGround: proof_ar_inf_constant;
    \wp::proof ArPointGround: control_ar_nan_sign;
    \wp::proof ArPointGround: control_ar_negative_zero;
    \wp::proof ArPointGround: control_ar_positive_inf;
    \wp::proof ArPointGround: control_ar_positive_zero;
    \wp::proof ArPointGround: wrong_ar_raw_nan_sign;
*/
/*@ terminates \true; assigns \nothing; ensures \result==0xfe00; */
uint16_t control_ar_nan_sign(void) { return ar_neon_halfword(UINT32_C(0xffc12345)); }
/*@ terminates \true; assigns \nothing; ensures \result==0x8000; */
uint16_t control_ar_negative_zero(void) {
  /*@ ghost proof_ar_zero_constant(); */
  return ar_rvv_halfword(UINT32_C(0x80000000));
}
/*@ terminates \true; assigns \nothing; ensures \result==0x7c00; */
uint16_t control_ar_positive_inf(void) {
  /*@ ghost proof_ar_inf_constant(); */
  return ar_neon_halfword(UINT32_C(0x7f800000));
}
/*@ terminates \true; assigns \nothing; ensures \result==0; */
uint16_t control_ar_positive_zero(void) {
  /*@ ghost proof_ar_zero_constant(); */
  return ar_rvv_halfword(0);
}

/*@ terminates \true; assigns \nothing; ensures \result==0x7e00; */
uint16_t wrong_ar_raw_nan_sign(void) { return ar_neon_halfword(UINT32_C(0xffc12345)); }
