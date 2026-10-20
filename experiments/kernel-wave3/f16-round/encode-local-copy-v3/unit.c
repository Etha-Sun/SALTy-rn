#include <stdint.h>
#include <string.h>

/* New C implementation experiment, not a proof of the original shim. */
/*@
 logic integer repr32(float x);
 logic float from_repr32(integer u);
 predicate lc_same(float x,float y)=
   (\eq_float(x,y)||(\is_NaN(x)&&\is_NaN(y))) &&
   ((\is_NaN(x)&&\is_NaN(y))||\sign(x)==\sign(y));
 logic integer lc_encoded(float x)=\is_NaN(x)?0x7fc00000:repr32(x);
*/

/*@ terminates \true; assigns \nothing;
    ensures lc_same(\result,from_repr32(u)); */
float lc_decode(uint32_t u) {
  float x;
  memcpy(&x,&u,sizeof x);
  return x;
}

/*@ terminates \true; assigns \nothing;
    ensures \result==lc_encoded(x); */
uint32_t lc_encode(float x) {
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

/*@ terminates \true; assigns \nothing;
    ensures \result==0x80000000; */
uint32_t control_negative_zero(void) {
  return lc_encode(lc_decode(UINT32_C(0x80000000)));
}
/*@ terminates \true; assigns \nothing;
    ensures \result==0x7f800000; */
uint32_t control_positive_inf(void) {
  return lc_encode(lc_decode(UINT32_C(0x7f800000)));
}
/*@ terminates \true; assigns \nothing;
    ensures \result==0x7fc00000; */
uint32_t control_canonical_nan(void) {
  return lc_encode(lc_decode(UINT32_C(0xffc12345)));
}
/*@ terminates \true; assigns \nothing; ensures \false; */
void wrong_false(void) {}
/*@ terminates \true; assigns \nothing;
    ensures \result==0xffc12345; */
uint32_t wrong_nan_inverse(void) {
  return lc_encode(lc_decode(UINT32_C(0xffc12345)));
}
