#include <stdint.h>
#include <string.h>

/*@ logic integer repr32(float x);
    logic float from_repr32(integer u);
    predicate same_value(float a,float b) =
      \eq_float(a,b) || (\is_NaN(a) && \is_NaN(b));
    predicate same_float(float a,float b) =
      (\is_NaN(a) && \is_NaN(b)) ||
      (same_value(a,b) && \sign(a)==\sign(b)); */

/*@ assigns \nothing;
    ensures decoded: same_float(from_repr32(\result),x); */
uint32_t control_float_bits(float x) {
  uint32_t word;
  memcpy(&word,&x,4);
  /*@ assert control_word_copied: word==*(uint32_t*)&x; */
  /*@ assert control_decoded: same_float(from_repr32(word),x); */
  return word;
}

/*@ assigns \nothing;
    ensures decoded: same_float(\result,from_repr32(word)); */
float control_bits_float(uint32_t word) {
  float x;
  memcpy(&x,&word,4);
  /*@ assert control_bits_copied: *(uint32_t*)&x==word; */
  return x;
}

/*@ assigns \nothing; ensures \true; */
void control_true(void) {}

/*@ assigns \nothing; ensures \false; */
void control_false(void) {}

/*@ assigns \nothing; ensures same_float(\result,(float)3.0); */
float control_add(void) { return (float)1.0+(float)2.0; }

/*@ assigns \nothing; ensures \sign(\result)==\sign((float)-1.0); */
float control_negative_zero(void) { return -0.0f; }

/*@ assigns \nothing; ensures \result==word; */
uint32_t control_word_copy(uint32_t word) {
  uint32_t result;
  memcpy(&result,&word,4);
  return result;
}
