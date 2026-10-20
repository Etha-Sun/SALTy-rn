#include <stdint.h>
/*@ \wp::strategy SMT30: \prover("z3","cvc5",30);
    \wp::strategy Bit32: \tactic("Wp.bitwised",\param("Wp.bitwised.range",32),\children(SMT30)),SMT30;
    \wp::proof Bit32: proof_quiet_positive,proof_quiet_negative; */
/*@ requires 2139095040<u<2147483648;
    terminates \true; assigns \nothing;
    ensures 2139095040<(u|4194304)<2147483648; */
void proof_quiet_positive(uint32_t u) {
 if (u < 2143289344) {
   //@ assert set_bit: (u|4194304)==u+4194304;
 } else {
   //@ assert keep_bit: (u|4194304)==u;
 }
}
/*@ requires 4286578688<u<4294967296;
    terminates \true; assigns \nothing;
    ensures 4286578688<(u|4194304)<4294967296; */
void proof_quiet_negative(uint32_t u) {
 if (u < 4290772992) {
   //@ assert set_bit: (u|4194304)==u+4194304;
 } else {
   //@ assert keep_bit: (u|4194304)==u;
 }
}
