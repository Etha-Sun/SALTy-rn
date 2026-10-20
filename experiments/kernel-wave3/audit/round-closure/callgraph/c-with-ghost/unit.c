#include "spec.h"

 
void proof_round_tail_separation(const float *src,float *dst,size_t total,size_t off) {}

 
void proof_nan32_classifier(uint32_t u) {}

 
void proof_repr_range(float x) {}

 
void proof_repr_value(float x) {}

 
void proof_repr_reencode(uint32_t u,float x) {}

 
void proof_add_nan(float a,float b) {}

 
void proof_sub_nan(float a,float b) {}

 
void proof_eq_nan(float a) {}

 
void proof_eq_refl(float a) {}

 
void proof_lt_gt(float a,float b) {}

 
void proof_qnan_scalar(uint32_t u) {
  proof_nan32_classifier(u);
  if (u < UINT32_C(0x80000000)) {
     
     
  } else {
     
     
  }
  proof_nan32_classifier(u|4194304);
}

 
void proof_bits_eq(float a,float b) {}

 
void proof_vx_bits(float vx,float x) {}

 
void proof_round_bits(float vrnd,float x) {}

 
void proof_round_cong(float vabs,float vmagic,float vrnd1,float vrnd,float x) {
   
   
   
}

 
void proof_magic_literal(void) {}

 
void proof_unary_abs_cong(float a,float b) {
  if (a != a) {
     
     
     
     
  } else {
     
    proof_bits_eq(a,b);
     
     
     
     
  }
}

 
void proof_magic_abs(float vmagic) {
  proof_nan32_classifier(1258291200);
  proof_repr_reencode(1258291200,vmagic);
   
   
   
   
   
   
}

 
void proof_round_cong2(float vabs,float vrnd1,float vrnd,float x) {
  proof_magic_literal();
   
   
   
}

 
void proof_lt_abs_cong(float vmagic,float vabs,float vx,float x) {
  proof_magic_abs(vmagic);
  proof_unary_abs_cong(vx,x);
   
   
   
   
}

 
void proof_neon_lane(float vx,float x,float vabs,float vmagic,uint32_t mask,float vrnd1,float vrnd,float vy) {
  if (x != x) {
     
     
    proof_add_nan(vabs,vmagic);
     
    proof_sub_nan(vrnd1,vmagic);
     
     
     
     
     
     
     
  } else if (vmagic < vabs) {
    proof_lt_abs_cong(vmagic,vabs,vx,x);
     
     
     
     
    proof_lt_gt(vmagic,vabs);
     
     
     
     
  } else {
     
    proof_lt_abs_cong(vmagic,vabs,vx,x);
     
     
    proof_round_cong(vabs,vmagic,vrnd1,vrnd,x);
     
    proof_lt_gt(vmagic,vabs);
     
     
    if (vrnd != vrnd) {
       
       
       
       
    } else {
       
      proof_round_bits(vrnd,x);
       
      proof_vx_bits(vx,x);
       
       
       
       
    }
  }
}

 
void proof_rvv_lane(float vx,float x,float vabs,_Bool cmp,float vrnd1,float vrnd,float vsgn,float vy1,_Bool is_nan,uint32_t vxu,uint32_t vxq,float vqnan,float vy) {
  if (x != x) {
     
    proof_eq_nan(vx);
     
     
    proof_qnan_scalar(vxu);
     
     
     
     
     
     
  } else if (8388608.0f < vabs) {
     
    proof_eq_refl(vx);
     
    proof_lt_gt(8388608.0f,vabs);
     
     
     
     
    proof_magic_literal();
     
     
     
  } else {
     
    proof_eq_refl(vx);
     
    proof_lt_gt(8388608.0f,vabs);
     
     
     
    proof_magic_literal();
     
    proof_round_cong2(vabs,vrnd1,vrnd,x);
     
    if (vrnd != vrnd) {
       
       
       
       
       
    } else {
       
      proof_round_bits(vrnd,x);
       
      proof_vx_bits(vx,x);
       
       
       
       
       
    }
  }
}

 
void proof_abs_mask_shift(uint32_t u) {}

 
void proof_abs_shift_arithmetic(uint32_t u) {}

 
void proof_abs_mask_arithmetic(uint32_t u) {
  proof_abs_mask_shift(u);
  proof_abs_shift_arithmetic(u);
}

 
void proof_mask_partition(uint32_t u) {}

 
void proof_mask_disjoint(uint32_t u) {}

 
void proof_sign_mask_arithmetic(uint32_t u) {
  proof_abs_mask_arithmetic(u);
  proof_mask_partition(u);
  proof_mask_disjoint(u);
}

 
void proof_sign_pair_disjoint(uint32_t u,uint32_t v) {}

 
void proof_disjoint_word_join(uint32_t x,uint32_t y) {}

 
void proof_disjoint_sign_join(uint32_t u,uint32_t v) {
  proof_sign_pair_disjoint(u,v);
  proof_disjoint_word_join(u&2147483647,v&2147483648);
}

 
void proof_nan_sign_join(uint32_t u,uint32_t v) {
  proof_abs_mask_arithmetic(u);
  proof_sign_mask_arithmetic(v);
  proof_disjoint_sign_join(u,v);
  proof_nan32_classifier(u);
  proof_nan32_classifier((u&2147483647)|(v&2147483648));
}

 
void proof_nan_sign_all(void) {
   
  for (uint64_t k=0;k<UINT64_C(4294967296);k++) {
     
    for (uint64_t l=0;l<UINT64_C(4294967296);l++) {
      proof_nan_sign_join((uint32_t)k,(uint32_t)l);
    }
  }
}

 
void proof_nan_abs_mask(uint32_t u) {
  proof_abs_mask_arithmetic(u);
  proof_nan32_classifier(u);
  proof_nan32_classifier(u&2147483647);
}

 
void proof_nan_abs_all(void) {
   
  for (uint64_t k=0;k<UINT64_C(4294967296);k++) {
    proof_nan_abs_mask((uint32_t)k);
  }
}

 
void proof_f32_tail_bits(size_t b) {
  switch (b) { case 0: break; case 4: break; case 8: break; case 12: break; }
}

 
void proof_output_range(const float *src, float *dst, size_t off, size_t len) {
   
  for (size_t k=0;k<off+len;k++) {
    if (k<off) {
       
    } else {
       
       
    }
  }
}

 
void proof_output_range4(const float *src, float *dst, size_t off) {
  proof_output_range(src,dst,off,4);
}

 
void proof_output_range2(const float *src, float *dst, size_t off) {
  proof_output_range(src,dst,off,2);
}

 
void proof_output_range1(const float *src, float *dst, size_t off) {
  proof_output_range(src,dst,off,1);
}

 
void proof_value_join3(float a,float c,const float *p) {}

 
void proof_join_all(const float *input,const float *left,const float *right,size_t n) {
   
  for (size_t k=0;k<n;k++) {
    proof_value_join3(left[k],right[k],input+k);
  }
}

 
void proof_store4_join(const float *i_base,float *o_base,float32x4_t vy,size_t off)  {
   
   
   
   
   
   
   
   
}

 
void proof_vget2_join(const float *i_base,float32x2_t vy_lo,float32x4_t vy,size_t off,size_t s)  {
   
   
   
   
   
   
}

 
void proof_store2_join(const float *i_base,float *o_base,float32x2_t vy_lo,size_t off) {}

 
void proof_store1_join(const float *i_base,float *o_base,float32x2_t vy_lo,size_t off) {}

 
void proof_store_join(const float *i_base,float *o_base,vfloat32m8_t vy,size_t off,size_t vl) {}

#include "base.c"
#include "float_ops.c"
#include "representation.c"
#include "sub.c"
#include "bits.c"
#include "mask.c"
#include "neon.c"
#include "rvv.c"
#include "harness.c"
