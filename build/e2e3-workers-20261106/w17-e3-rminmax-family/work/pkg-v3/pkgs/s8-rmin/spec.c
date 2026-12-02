/* s8-rmin: A = impl/s8-rmin-neon-u32-acc2.c (NEON, unmodified); B = variants/s8-rmin-rvv-u8v.tu.c (RVV): the tail-undisturbed (_tu) FIX of
 * impl/s8-rmin-rvv-u8v.c, NOT the original. The original B is NOT equivalent to A (see ledger.json, gate original_counterexample);
 * this file and the proofs below are about A versus the fixed B.
 * Review scope: input domain (Require), observation (Ensure + spec/observation.v), call sequence.
 *   Require: 0 < n <= 2^63-1 (ptrdiff-representable object size); the n input bytes are readable;
 *            the two output areas are distinct writable cells holding the same initial value(s)
 *            (the reduction accumulates onto the initial output value); every value of the element type
 *            is allowed for input and initial outputs.
 *   Ensure : the outputs of the two kernels are related by outputs_related (spec/observation.v: equality).
 * The callees contracts are in proof/bridge/bridge.c (bodies: A = the unmodified NEON kernel, B = the tail-undisturbed variant
 * (not the original B), both proved in the units; see ledger.json).
 */
/*@ Import Coq Require Import VekLib.Vspec */
/*@ Import Coq Require Import VektoSpec.Observation */
/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)
               (rmin_values : Z -> Z -> list Z -> Z)
               (outputs_related : Z -> Z -> Prop)
               (returned_one : Z -> Prop) */
typedef unsigned long long size_t;
typedef signed char int8_t;

int equivalent(size_t n, const int8_t* input, int8_t* out_neon, int8_t* out_rvv)
/*@ With (A : list Z) (Init : Z)
    Require 0 < n && n <= 9223372036854775807 && input != 0 && out_neon != 0 && out_rvv != 0 &&
            -128 <= Init && Init <= 127 &&
            CharArray::full(input, n, A) * store(out_neon, char, Init) * store(out_rvv, char, Init)
    Ensure exists (X : Z) (Y : Z), __return == 1 && outputs_related(X, Y) &&
           CharArray::full(input@pre, n@pre, A) * store(out_neon@pre, char, X) * store(out_rvv@pre, char, Y) */
{
  xnn_s8_rmin_ukernel__neon_u32_acc2(n, input, out_neon, 0);
  xnn_s8_rmin_ukernel__rvv_u8v(n, input, out_rvv, 0);
  return compare_outputs(out_neon, out_rvv);
}
