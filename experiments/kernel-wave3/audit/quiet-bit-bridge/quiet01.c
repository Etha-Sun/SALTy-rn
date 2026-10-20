#include <stdint.h>
/*@ \wp::strategy SMT30: \prover("z3","cvc5",30);
    \wp::strategy Bit32: \tactic("Wp.bitwised",\param("Wp.bitwised.range",32),\children(SMT30)),SMT30;
    \wp::proof Bit32: proof_quiet_exponent,proof_quiet_set;
    \wp::strategy ShiftSMT: \tactic("Wp.shift",\ingoal(X >> K),\children(SMT30)),SMT30;
    \wp::proof ShiftSMT: proof_shift_arithmetic; */
/*@ terminates \true; assigns \nothing;
    ensures ((u|4194304)>>23)==(u>>23); */
void proof_quiet_exponent(uint32_t u) {}
/*@ terminates \true; assigns \nothing;
    ensures ((u|4194304)&4194304)==4194304; */
void proof_quiet_set(uint32_t u) {}
/*@ terminates \true; assigns \nothing;
    ensures shift_le: (u>>23)<=u/8388608;
    ensures div_le: u/8388608<=(u>>23); */
void proof_shift_arithmetic(uint32_t u) {}
/*@ requires 2139095040<u<2147483648;
    terminates \true; assigns \nothing;
    ensures 2139095040<(u|4194304)<2147483648; */
void proof_quiet_positive(uint32_t u) {
  proof_quiet_exponent(u);
  proof_quiet_set(u);
  proof_shift_arithmetic(u);
  proof_shift_arithmetic(u|4194304);
}
/*@ requires 4286578688<u<4294967296;
    terminates \true; assigns \nothing;
    ensures 4286578688<(u|4194304)<4294967296; */
void proof_quiet_negative(uint32_t u) {
  proof_quiet_exponent(u);
  proof_quiet_set(u);
  proof_shift_arithmetic(u);
  proof_shift_arithmetic(u|4194304);
}
