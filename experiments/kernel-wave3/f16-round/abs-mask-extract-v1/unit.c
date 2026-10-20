#include <stdint.h>

/* Exact integer proof shape from round-closure/unit.c:297-310.
 * New isolated verification in the 3500-file f16 native/fabs model.
 * This does not assert any native float abs/value relationship. */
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
    ensures \result==(u&0x7fffffff); */
uint32_t extracted_abs_word(uint32_t u) {
  /*@ ghost proof_abs_mask_arithmetic(u); */
  if (u>=UINT32_C(0x80000000)) return u-UINT32_C(0x80000000);
  return u;
}

/*@ terminates \true; assigns \nothing;
    ensures \result==0x7fc12345; */
uint32_t control_clear_nan_sign(void) {
  return extracted_abs_word(UINT32_C(0xffc12345));
}

/*@ terminates \true; assigns \nothing; ensures \false; */
void wrong_false(void) {}

/*@ terminates \true; assigns \nothing;
    ensures \result==0xffc12345; */
uint32_t wrong_keep_nan_sign(void) {
  return extracted_abs_word(UINT32_C(0xffc12345));
}
