#include "spec.h"
/*@ ghost
/@ requires round_sep_bound: off+2<=total;
    requires round_sep_whole: \separated(dst+(0..total-1),src+(0..total+2));
    terminates \true; assigns \nothing;
    ensures round_sep_lane2: \separated(src+(off+2),dst+(off..off+1));
    ensures round_sep_lane3: \separated(src+(off+3),dst+(off..off+1)); @/
void proof_round_tail_separation(const float *src,float *dst,size_t total,size_t off) {}

/@ requires 0<=u<4294967296;
    terminates \true; assigns \nothing;
    ensures \is_NaN(from_repr32(u)) <==>
      ((2139095040<u<2147483648) || (4286578688<u<4294967296)); @/
void proof_nan32_classifier(uint32_t u) {}

/@ terminates \true; assigns \nothing;
    ensures 0<=repr32(x)<4294967296; @/
void proof_repr_range(float x) {}

/@ terminates \true; assigns \nothing;
    ensures !\is_NaN(x) ==> same_float(from_repr32(repr32(x)),x); @/
void proof_repr_value(float x) {}

/@ requires 0<=u<4294967296;
    requires same_float(from_repr32(u),x);
    terminates \true; assigns \nothing;
    ensures !\is_NaN(x) ==> repr32(x)==u; @/
void proof_repr_reencode(uint32_t u,float x) {}

/@ requires \is_NaN(a); terminates \true; assigns \nothing;
    ensures \is_NaN(fp_add32(a,b)); @/
void proof_add_nan(float a,float b) {}

/@ requires \is_NaN(a); terminates \true; assigns \nothing;
    ensures \is_NaN(fp_sub32(a,b)); @/
void proof_sub_nan(float a,float b) {}

/@ requires \is_NaN(a); terminates \true; assigns \nothing;
    ensures !\eq_float(a,a); @/
void proof_eq_nan(float a) {}

/@ requires !\is_NaN(a); terminates \true; assigns \nothing;
    ensures \eq_float(a,a); @/
void proof_eq_refl(float a) {}

/@ terminates \true; assigns \nothing;
    ensures \lt_float(a,b) <==> \gt_float(b,a); @/
void proof_lt_gt(float a,float b) {}

/@ requires \is_NaN(from_repr32(u));
    terminates \true; assigns \nothing;
    ensures \is_NaN(from_repr32(u|4194304)); @/
void proof_qnan_scalar(uint32_t u) {
  proof_nan32_classifier(u);
  if (u < UINT32_C(0x80000000)) {
    /@ assert integration_positive_nan_range: 2139095040<u<2147483648; @/
    /@ assert integration_positive_quiet_range: 2139095040<(u|4194304)<2147483648; @/
  } else {
    /@ assert integration_negative_nan_range: 4286578688<u<4294967296; @/
    /@ assert integration_negative_quiet_range: 4286578688<(u|4194304)<4294967296; @/
  }
  proof_nan32_classifier(u|4194304);
}

/@ requires same_float(a,b);
    requires !\is_NaN(a);
    terminates \true; assigns \nothing;
    ensures repr32(a)==repr32(b); @/
void proof_bits_eq(float a,float b) {}

/@ requires same_float(vx,x);
    requires !\is_NaN(x);
    terminates \true; assigns \nothing;
    ensures repr32(vx)==repr32(x); @/
void proof_vx_bits(float vx,float x) {}

/@ requires same_float(vrnd,unary_round_abs(x));
    requires !\is_NaN(vrnd);
    terminates \true; assigns \nothing;
    ensures repr32(vrnd)==repr32(unary_round_abs(x)); @/
void proof_round_bits(float vrnd,float x) {}

/@ requires same_float(vabs,unary_abs(x));
    requires same_float(vmagic,from_repr32(1258291200));
    requires same_float(vrnd1,fp_add32(vabs,vmagic));
    requires same_float(vrnd,fp_sub32(vrnd1,vmagic));
    terminates \true; assigns \nothing;
    ensures same_float(vrnd,unary_round_abs(x)); @/
void proof_round_cong(float vabs,float vmagic,float vrnd1,float vrnd,float x) {
  /@ assert same_float(fp_add32(vabs,vmagic),fp_add32(unary_abs(x),from_repr32(1258291200))); @/
  /@ assert same_float(fp_sub32(vrnd1,vmagic),fp_sub32(fp_add32(vabs,vmagic),vmagic)); @/
  /@ assert same_float(vrnd,unary_round_abs(x)); @/
}

/@ terminates \true; assigns \nothing;
    ensures same_float(from_repr32(1258291200),8388608.0f); @/
void proof_magic_literal(void) {}

/@ requires same_float(a,b);
    terminates \true; assigns \nothing;
    ensures same_float(unary_abs(a),unary_abs(b)); @/
void proof_unary_abs_cong(float a,float b) {
  if (a != a) {
    /@ assert \is_NaN(b); @/
    /@ assert unary_abs(a)==a; @/
    /@ assert unary_abs(b)==b; @/
    /@ assert same_float(unary_abs(a),unary_abs(b)); @/
  } else {
    /@ assert !\is_NaN(b); @/
    proof_bits_eq(a,b);
    /@ assert repr32(b)==repr32(a); @/
    /@ assert unary_abs(a)==from_repr32(repr32(a)&2147483647); @/
    /@ assert unary_abs(b)==from_repr32(repr32(b)&2147483647); @/
    /@ assert same_float(unary_abs(a),unary_abs(b)); @/
  }
}

/@ requires same_float(vmagic,from_repr32(1258291200));
    terminates \true; assigns \nothing;
    ensures same_float(unary_abs(vmagic),vmagic); @/
void proof_magic_abs(float vmagic) {
  proof_nan32_classifier(1258291200);
  proof_repr_reencode(1258291200,vmagic);
  /@ assert !\is_NaN(vmagic); @/
  /@ assert repr32(vmagic)==1258291200; @/
  /@ assert integration_magic_mask: (1258291200&2147483647)==1258291200; @/
  /@ assert integration_magic_payload: (repr32(vmagic)&2147483647)==1258291200; @/
  /@ assert unary_abs(vmagic)==from_repr32(1258291200); @/
  /@ assert same_float(unary_abs(vmagic),vmagic); @/
}

/@ requires same_float(vabs,unary_abs(x));
    requires same_float(vrnd1,fp_add32(vabs,8388608.0f));
    requires same_float(vrnd,fp_sub32(vrnd1,8388608.0f));
    terminates \true; assigns \nothing;
    ensures same_float(vrnd,unary_round_abs(x)); @/
void proof_round_cong2(float vabs,float vrnd1,float vrnd,float x) {
  proof_magic_literal();
  /@ assert same_float(fp_add32(vabs,8388608.0f),fp_add32(unary_abs(x),from_repr32(1258291200))); @/
  /@ assert same_float(fp_sub32(vrnd1,8388608.0f),fp_sub32(fp_add32(vabs,8388608.0f),8388608.0f)); @/
  /@ assert same_float(vrnd,unary_round_abs(x)); @/
}

/@ requires same_float(vmagic,from_repr32(1258291200));
    requires same_float(vabs,unary_abs(x));
    requires same_float(vx,x);
    terminates \true; assigns \nothing;
    ensures (\lt_float(unary_abs(vmagic),unary_abs(vx)) <==> \lt_float(vmagic,vabs)); @/
void proof_lt_abs_cong(float vmagic,float vabs,float vx,float x) {
  proof_magic_abs(vmagic);
  proof_unary_abs_cong(vx,x);
  /@ assert same_float(unary_abs(vmagic),vmagic); @/
  /@ assert same_float(unary_abs(vx),unary_abs(x)); @/
  /@ assert same_float(unary_abs(vx),vabs); @/
  /@ assert (\lt_float(unary_abs(vmagic),unary_abs(vx)) <==> \lt_float(vmagic,vabs)); @/
}

/@ requires same_float(vx,x);
    requires same_float(vabs,unary_abs(x));
    requires same_float(vmagic,from_repr32(1258291200));
    requires mask == ((\lt_float(unary_abs(vmagic),unary_abs(vx)) ? 4294967295 : 0) | 2147483648);
    requires same_float(vrnd1,fp_add32(vabs,vmagic));
    requires same_float(vrnd,fp_sub32(vrnd1,vmagic));
    requires (mask==4294967295 ==> same_float(vy,vx)) &&
             (mask==2147483648 && !\is_NaN(vx) && !\is_NaN(vrnd) ==>
                same_float(vy,from_repr32((repr32(vx)&2147483648)|(repr32(vrnd)&2147483647)))) &&
             (mask==2147483648 && \is_NaN(vrnd) ==> \is_NaN(vy));
    terminates \true; assigns \nothing;
    ensures same_value(vy,unary_value(x)); @/
void proof_neon_lane(float vx,float x,float vabs,float vmagic,uint32_t mask,float vrnd1,float vrnd,float vy) {
  if (x != x) {
    /@ assert \is_NaN(vx); @/
    /@ assert \is_NaN(vabs); @/
    proof_add_nan(vabs,vmagic);
    /@ assert \is_NaN(vrnd1); @/
    proof_sub_nan(vrnd1,vmagic);
    /@ assert \is_NaN(vrnd); @/
    /@ assert !\lt_float(unary_abs(vmagic),unary_abs(vx)); @/
    /@ assert mask==2147483648; @/
    /@ assert \is_NaN(vy); @/
    /@ assert unary_value(x)==x; @/
    /@ assert same_value(vy,x); @/
    /@ assert same_value(vy,unary_value(x)); @/
  } else if (vmagic < vabs) {
    proof_lt_abs_cong(vmagic,vabs,vx,x);
    /@ assert \lt_float(unary_abs(vmagic),unary_abs(vx)); @/
    /@ assert mask==4294967295; @/
    /@ assert same_float(vy,vx); @/
    /@ assert same_float(vy,x); @/
    proof_lt_gt(vmagic,vabs);
    /@ assert \gt_float(vabs,vmagic); @/
    /@ assert \gt_float(unary_abs(x),from_repr32(1258291200)); @/
    /@ assert unary_value(x)==x; @/
    /@ assert same_value(vy,unary_value(x)); @/
  } else {
    /@ assert !\is_NaN(vx); @/
    proof_lt_abs_cong(vmagic,vabs,vx,x);
    /@ assert !\lt_float(unary_abs(vmagic),unary_abs(vx)); @/
    /@ assert mask==2147483648; @/
    proof_round_cong(vabs,vmagic,vrnd1,vrnd,x);
    /@ assert same_float(vrnd,unary_round_abs(x)); @/
    proof_lt_gt(vmagic,vabs);
    /@ assert !\gt_float(vabs,vmagic); @/
    /@ assert !\gt_float(unary_abs(x),from_repr32(1258291200)); @/
    if (vrnd != vrnd) {
      /@ assert \is_NaN(vy); @/
      /@ assert \is_NaN(unary_round_abs(x)); @/
      /@ assert \is_NaN(unary_value(x)); @/
      /@ assert same_value(vy,unary_value(x)); @/
    } else {
      /@ assert !\is_NaN(unary_round_abs(x)); @/
      proof_round_bits(vrnd,x);
      /@ assert repr32(unary_round_abs(x))==repr32(vrnd); @/
      proof_vx_bits(vx,x);
      /@ assert repr32(vx)==repr32(x); @/
      /@ assert same_float(vy,from_repr32((repr32(vx)&2147483648)|(repr32(vrnd)&2147483647))); @/
      /@ assert unary_value(x)==from_repr32((repr32(vx)&2147483648)|(repr32(vrnd)&2147483647)); @/
      /@ assert same_value(vy,unary_value(x)); @/
    }
  }
}

/@ requires same_float(vx,x);
    requires same_float(vabs,unary_abs(x));
    requires cmp <==> \gt_float(vabs,8388608.0f);
    requires same_float(vrnd1,fp_add32(vabs,8388608.0f));
    requires same_float(vrnd,fp_sub32(vrnd1,8388608.0f));
    requires (\is_NaN(vrnd) ==> \is_NaN(vsgn)) &&
             (!\is_NaN(vrnd) && !\is_NaN(vx) ==>
                same_float(vsgn,from_repr32((repr32(vrnd)&2147483647)|(repr32(vx)&2147483648))));
    requires same_float(vy1, cmp ? vx : vsgn);
    requires is_nan <==> !\eq_float(vx,vx);
    requires (\is_NaN(vx) ==> \is_NaN(from_repr32(vxu)));
    requires vxq == (vxu|4194304);
    requires same_float(vqnan,from_repr32(vxq));
    requires same_float(vy, is_nan ? vqnan : vy1);
    terminates \true; assigns \nothing;
    ensures same_value(vy,unary_value(x)); @/
void proof_rvv_lane(float vx,float x,float vabs,_Bool cmp,float vrnd1,float vrnd,float vsgn,float vy1,_Bool is_nan,uint32_t vxu,uint32_t vxq,float vqnan,float vy) {
  if (x != x) {
    /@ assert \is_NaN(vx); @/
    proof_eq_nan(vx);
    /@ assert is_nan; @/
    /@ assert \is_NaN(from_repr32(vxu)); @/
    proof_qnan_scalar(vxu);
    /@ assert \is_NaN(from_repr32(vxq)); @/
    /@ assert \is_NaN(vqnan); @/
    /@ assert same_float(vy,vqnan); @/
    /@ assert \is_NaN(vy); @/
    /@ assert unary_value(x)==x; @/
    /@ assert same_value(vy,unary_value(x)); @/
  } else if (8388608.0f < vabs) {
    /@ assert !\is_NaN(vx); @/
    proof_eq_refl(vx);
    /@ assert !is_nan; @/
    proof_lt_gt(8388608.0f,vabs);
    /@ assert cmp; @/
    /@ assert same_float(vy1,vx); @/
    /@ assert same_float(vy,vx); @/
    /@ assert same_float(vy,x); @/
    proof_magic_literal();
    /@ assert \gt_float(unary_abs(x),from_repr32(1258291200)); @/
    /@ assert unary_value(x)==x; @/
    /@ assert same_value(vy,unary_value(x)); @/
  } else {
    /@ assert !\is_NaN(vx); @/
    proof_eq_refl(vx);
    /@ assert !is_nan; @/
    proof_lt_gt(8388608.0f,vabs);
    /@ assert !cmp; @/
    /@ assert same_float(vy1,vsgn); @/
    /@ assert same_float(vy,vsgn); @/
    proof_magic_literal();
    /@ assert !\gt_float(unary_abs(x),from_repr32(1258291200)); @/
    proof_round_cong2(vabs,vrnd1,vrnd,x);
    /@ assert same_float(vrnd,unary_round_abs(x)); @/
    if (vrnd != vrnd) {
      /@ assert \is_NaN(vsgn); @/
      /@ assert \is_NaN(vy); @/
      /@ assert \is_NaN(unary_round_abs(x)); @/
      /@ assert \is_NaN(unary_value(x)); @/
      /@ assert same_value(vy,unary_value(x)); @/
    } else {
      /@ assert !\is_NaN(unary_round_abs(x)); @/
      proof_round_bits(vrnd,x);
      /@ assert repr32(unary_round_abs(x))==repr32(vrnd); @/
      proof_vx_bits(vx,x);
      /@ assert repr32(vx)==repr32(x); @/
      /@ assert same_float(vsgn,from_repr32((repr32(vrnd)&2147483647)|(repr32(vx)&2147483648))); @/
      /@ assert unary_value(x)==from_repr32((repr32(vrnd)&2147483647)|(repr32(x)&2147483648)); @/
      /@ assert same_float(vy,unary_value(x)); @/
      /@ assert same_value(vy,unary_value(x)); @/
    }
  }
}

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

/@ requires 0<=u<4294967296; terminates \true; assigns \nothing;
    ensures ((u&2147483647)|(u&2147483648))==u; @/
void proof_mask_partition(uint32_t u) {}

/@ requires 0<=u<4294967296; terminates \true; assigns \nothing;
    ensures ((u&2147483647)&(u&2147483648))==0; @/
void proof_mask_disjoint(uint32_t u) {}

/@ requires 0<=u<4294967296; terminates \true; assigns \nothing;
    ensures (u&2147483648)==(u<2147483648?0:2147483648); @/
void proof_sign_mask_arithmetic(uint32_t u) {
  proof_abs_mask_arithmetic(u);
  proof_mask_partition(u);
  proof_mask_disjoint(u);
}

/@ requires 0<=u<4294967296 && 0<=v<4294967296;
    terminates \true; assigns \nothing;
    ensures ((u&2147483647)&(v&2147483648))==0; @/
void proof_sign_pair_disjoint(uint32_t u,uint32_t v) {}

/@ requires (x&y)==0;
    terminates \true; assigns \nothing;
    ensures (x|y)==x+y; @/
void proof_disjoint_word_join(uint32_t x,uint32_t y) {}

/@ requires 0<=u<4294967296 && 0<=v<4294967296;
    terminates \true; assigns \nothing;
    ensures ((u&2147483647)|(v&2147483648))==(u&2147483647)+(v&2147483648); @/
void proof_disjoint_sign_join(uint32_t u,uint32_t v) {
  proof_sign_pair_disjoint(u,v);
  proof_disjoint_word_join(u&2147483647,v&2147483648);
}

/@ requires 0<=u<4294967296 && 0<=v<4294967296;
    terminates \true; assigns \nothing;
    ensures \is_NaN(from_repr32(u)) ==>
      \is_NaN(from_repr32((u&2147483647)|(v&2147483648))); @/
void proof_nan_sign_join(uint32_t u,uint32_t v) {
  proof_abs_mask_arithmetic(u);
  proof_sign_mask_arithmetic(v);
  proof_disjoint_sign_join(u,v);
  proof_nan32_classifier(u);
  proof_nan32_classifier((u&2147483647)|(v&2147483648));
}

/@ terminates \true; assigns \nothing;
    ensures \forall integer u,v; 0<=u<4294967296 && 0<=v<4294967296 ==>
      (\is_NaN(from_repr32(u)) ==>
       \is_NaN(from_repr32((u&2147483647)|(v&2147483648)))); @/
void proof_nan_sign_all(void) {
  /@ loop invariant 0<=k<=4294967296;
      loop invariant \forall integer u,v; 0<=u<k && 0<=v<4294967296 ==>
        (\is_NaN(from_repr32(u)) ==>
         \is_NaN(from_repr32((u&2147483647)|(v&2147483648))));
      loop assigns k;
      loop variant 4294967296-k; @/
  for (uint64_t k=0;k<UINT64_C(4294967296);k++) {
    /@ loop invariant 0<=l<=4294967296;
        loop invariant \forall integer v; 0<=v<l ==>
          (\is_NaN(from_repr32(k)) ==>
           \is_NaN(from_repr32((k&2147483647)|(v&2147483648))));
        loop assigns l;
        loop variant 4294967296-l; @/
    for (uint64_t l=0;l<UINT64_C(4294967296);l++) {
      proof_nan_sign_join((uint32_t)k,(uint32_t)l);
    }
  }
}

/@ requires 0<=u<4294967296;
    terminates \true; assigns \nothing;
    ensures \is_NaN(from_repr32(u)) ==>
            \is_NaN(from_repr32(u&2147483647)); @/
void proof_nan_abs_mask(uint32_t u) {
  proof_abs_mask_arithmetic(u);
  proof_nan32_classifier(u);
  proof_nan32_classifier(u&2147483647);
}

/@ terminates \true; assigns \nothing;
    ensures \forall integer u; 0<=u<4294967296 ==>
      (\is_NaN(from_repr32(u)) ==> \is_NaN(from_repr32(u&2147483647))); @/
void proof_nan_abs_all(void) {
  /@ loop invariant 0<=k<=4294967296;
      loop invariant \forall integer u; 0<=u<k ==>
        (\is_NaN(from_repr32(u)) ==> \is_NaN(from_repr32(u&2147483647)));
      loop assigns k;
      loop variant 4294967296-k; @/
  for (uint64_t k=0;k<UINT64_C(4294967296);k++) {
    proof_nan_abs_mask((uint32_t)k);
  }
}

/@ requires b==0 || b==4 || b==8 || b==12;
    terminates \true;
    assigns \nothing;
    ensures tail_eight: ((b & 8) != 0) <==> (b==8 || b==12);
    ensures tail_four: ((b & 4) != 0) <==> (b==4 || b==12);
    ensures tail_parts: b/4 == ((b & 8) != 0 ? 2 : 0) + ((b & 4) != 0 ? 1 : 0);
    ensures tail_remaining: (b%8)/4 == ((b & 4) != 0 ? 1 : 0);
    ensures tail_after_two: b/4 - ((b & 8) != 0 ? 2 : 0) == (b%8)/4; @/
void proof_f32_tail_bits(size_t b) {
  switch (b) { case 0: break; case 4: break; case 8: break; case 12: break; }
}

/@ requires 0<len && off<=SIZE_MAX-len;
    requires \valid_read(src+(0..off+len-1));
    requires \valid(dst+(0..off+len-1));
    requires \forall integer j; 0<=j<off ==> same_value(dst[j],unary_value(src[j]));
    requires round_range_values: \forall integer j; off<=j<off+len ==> same_value(dst[j],unary_value(src[j]));
    terminates \true;
    assigns \nothing;
    ensures \forall integer j; 0<=j<off+len ==> same_value(dst[j],unary_value(src[j])); @/
void proof_output_range(const float *src, float *dst, size_t off, size_t len) {
  /@ loop invariant 0<=k<=off+len;
      loop invariant \forall integer j; 0<=j<k ==> same_value(dst[j],unary_value(src[j]));
      loop assigns k;
      loop variant off+len-k; @/
  for (size_t k=0;k<off+len;k++) {
    if (k<off) {
      /@ assert same_value(dst[k],unary_value(src[k])); @/
    } else {
      /@ assert off<=k<off+len; @/
      /@ assert same_value(dst[k],unary_value(src[k])); @/
    }
  }
}

/@ requires off<=SIZE_MAX-4;
    requires \valid_read(src+(0..off+3));
    requires \valid(dst+(0..off+3));
    requires \forall integer j; 0<=j<off ==> same_value(dst[j],unary_value(src[j]));
    requires same_value(dst[off],unary_value(src[off]));
    requires same_value(dst[off+1],unary_value(src[off+1]));
    requires same_value(dst[off+2],unary_value(src[off+2]));
    requires same_value(dst[off+3],unary_value(src[off+3]));
    terminates \true;
    assigns \nothing;
    ensures \forall integer j; 0<=j<off+4 ==> same_value(dst[j],unary_value(src[j])); @/
void proof_output_range4(const float *src, float *dst, size_t off) {
  proof_output_range(src,dst,off,4);
}

/@ requires off<=SIZE_MAX-2;
    requires \valid_read(src+(0..off+1));
    requires \valid(dst+(0..off+1));
    requires \forall integer j; 0<=j<off ==> same_value(dst[j],unary_value(src[j]));
    requires same_value(dst[off],unary_value(src[off]));
    requires same_value(dst[off+1],unary_value(src[off+1]));
    terminates \true;
    assigns \nothing;
    ensures \forall integer j; 0<=j<off+2 ==> same_value(dst[j],unary_value(src[j])); @/
void proof_output_range2(const float *src, float *dst, size_t off) {
  proof_output_range(src,dst,off,2);
}

/@ requires off<=SIZE_MAX-1;
    requires \valid_read(src+(0..off));
    requires \valid(dst+(0..off));
    requires \forall integer j; 0<=j<off ==> same_value(dst[j],unary_value(src[j]));
    requires same_value(dst[off],unary_value(src[off]));
    terminates \true;
    assigns \nothing;
    ensures \forall integer j; 0<=j<off+1 ==> same_value(dst[j],unary_value(src[j])); @/
void proof_output_range1(const float *src, float *dst, size_t off) {
  proof_output_range(src,dst,off,1);
}

/@ requires same_value(a,unary_value(p[0]));
    requires same_value(c,unary_value(p[0]));
    terminates \true;
    assigns \nothing;
    ensures same_value(a,c); @/
void proof_value_join3(float a,float c,const float *p) {}

/@ requires \valid_read(input+(0..n-1));
    requires \valid_read(left+(0..n-1));
    requires \valid_read(right+(0..n-1));
    requires \forall integer j; 0<=j<n ==> same_value(left[j],unary_value(input[j]));
    requires \forall integer j; 0<=j<n ==> same_value(right[j],unary_value(input[j]));
    terminates \true; assigns \nothing;
    ensures \forall integer j; 0<=j<n ==> same_value(left[j],right[j]); @/
void proof_join_all(const float *input,const float *left,const float *right,size_t n) {
  /@ loop invariant 0<=k<=n;
      loop invariant \forall integer j; 0<=j<k ==> same_value(left[j],right[j]);
      loop assigns k; loop variant n-k; @/
  for (size_t k=0;k<n;k++) {
    proof_value_join3(left[k],right[k],input+k);
  }
}

/@ requires \forall integer j; 0<=j<4 ==> same_value(vy.lane[j],unary_value(i_base[off+j]));
    requires \forall integer j; 0<=j<4 ==> same_float(o_base[off+j],vy.lane[j]);
    terminates \true; assigns \nothing;
    ensures same_value(o_base[off+0],unary_value(i_base[off+0]));
    ensures same_value(o_base[off+1],unary_value(i_base[off+1]));
    ensures same_value(o_base[off+2],unary_value(i_base[off+2]));
    ensures same_value(o_base[off+3],unary_value(i_base[off+3])); @/
void proof_store4_join(const float *i_base,float *o_base,float32x4_t vy,size_t off)  {
  /@ assert integration_store4_value_0: same_value(o_base[off+0],vy.lane[0]); @/
  /@ assert integration_store4_join_0: same_value(o_base[off+0],unary_value(i_base[off+0])); @/
  /@ assert integration_store4_value_1: same_value(o_base[off+1],vy.lane[1]); @/
  /@ assert integration_store4_join_1: same_value(o_base[off+1],unary_value(i_base[off+1])); @/
  /@ assert integration_store4_value_2: same_value(o_base[off+2],vy.lane[2]); @/
  /@ assert integration_store4_join_2: same_value(o_base[off+2],unary_value(i_base[off+2])); @/
  /@ assert integration_store4_value_3: same_value(o_base[off+3],vy.lane[3]); @/
  /@ assert integration_store4_join_3: same_value(o_base[off+3],unary_value(i_base[off+3])); @/
}

/@ requires round_vget2_lane_map: \forall integer j; 0<=j<2 ==> same_float(vy_lo.lane[j],vy.lane[j+s]);
    requires round_vget2_values: \forall integer j; 0<=j<2 ==> same_value(vy.lane[j+s],unary_value(i_base[off+j]));
    terminates \true; assigns \nothing;
    ensures same_value(vy_lo.lane[0],unary_value(i_base[off+0]));
    ensures same_value(vy_lo.lane[1],unary_value(i_base[off+1])); @/
void proof_vget2_join(const float *i_base,float32x2_t vy_lo,float32x4_t vy,size_t off,size_t s)  {
  /@ assert round_vget2_operand_0: same_value(vy.lane[s],unary_value(i_base[off])); @/
  /@ assert round_vget2_operand_1: same_value(vy.lane[s+1],unary_value(i_base[off+1])); @/
  /@ assert integration_vget2_value_0: same_value(vy_lo.lane[0],vy.lane[s+0]); @/
  /@ assert integration_vget2_join_0: same_value(vy_lo.lane[0],unary_value(i_base[off+0])); @/
  /@ assert integration_vget2_value_1: same_value(vy_lo.lane[1],vy.lane[s+1]); @/
  /@ assert integration_vget2_join_1: same_value(vy_lo.lane[1],unary_value(i_base[off+1])); @/
}

/@ requires same_value(vy_lo.lane[0],unary_value(i_base[off+0]));
    requires same_value(vy_lo.lane[1],unary_value(i_base[off+1]));
    requires same_float(o_base[off+0],vy_lo.lane[0]);
    requires same_float(o_base[off+1],vy_lo.lane[1]);
    terminates \true; assigns \nothing;
    ensures same_value(o_base[off+0],unary_value(i_base[off+0]));
    ensures same_value(o_base[off+1],unary_value(i_base[off+1])); @/
void proof_store2_join(const float *i_base,float *o_base,float32x2_t vy_lo,size_t off) {}

/@ requires same_value(vy_lo.lane[0],unary_value(i_base[off+0]));
    requires same_float(o_base[off+0],vy_lo.lane[0]);
    terminates \true; assigns \nothing;
    ensures same_value(o_base[off+0],unary_value(i_base[off+0])); @/
void proof_store1_join(const float *i_base,float *o_base,float32x2_t vy_lo,size_t off) {}

/@ requires round_store_source: \forall integer j; 0<=j<vl ==> same_value(vy.lane[j],unary_value(i_base[off+j]));
    requires round_store_written: \forall integer j; 0<=j<vl ==> same_float(o_base[off+j],vy.lane[j]);
    terminates \true; assigns \nothing;
    ensures round_store_values: \forall integer j; 0<=j<vl ==> same_value(o_base[off+j],unary_value(i_base[off+j])); @/
void proof_store_join(const float *i_base,float *o_base,vfloat32m8_t vy,size_t off,size_t vl) {}
*/
#include "base.c"
#include "float_ops.c"
#include "representation.c"
#include "sub.c"
#include "bits.c"
#include "mask.c"
#include "neon.c"
#include "rvv.c"
#include "harness.c"
