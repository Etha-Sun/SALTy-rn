/* s8-rminmax: A = impl/s8-rminmax-neon-u32-acc2.c (NEON), B = impl/s8-rminmax-rvv-u8v.c (RVV); both unmodified in impl/.
 * Review scope: input domain (Require), observation (Ensure + spec/observation.v), call sequence.
 *   Require: 0 < n <= 2^63-1 (ptrdiff-representable object size); the n input bytes are readable;
 *            the two output areas are distinct writable cells holding the same initial value(s)
 *            (the reduction accumulates onto the initial output value); every value of the element type
 *            is allowed for input and initial outputs.
 *   Ensure : the outputs of the two kernels are related by outputs_related (spec/observation.v: equality).
 * The callees contracts are in proof/bridge/bridge.c (A, B bodies: unmodified kernels, proved in the units;
 * B is the tail-undisturbed variant, see ledger.json).
 */
/*@ Import Coq Require Import VekLib.Vspec */
/*@ Import Coq Require Import VektoSpec.Observation */
/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)
               (rmin_values : Z -> Z -> list Z -> Z)
               (rmax_values : Z -> Z -> list Z -> Z)
               (outputs_related : Z -> Z -> Prop)
               (returned_one : Z -> Prop) */
typedef unsigned long long size_t;
typedef signed char int8_t;

int equivalent(size_t n, const int8_t* input, int8_t* out_neon, int8_t* out_rvv)
/*@ With (A : list Z) (Imin : Z) (Imax : Z)
    Require 0 < n && n <= 9223372036854775807 && input != 0 && out_neon != 0 && out_rvv != 0 &&
            -128 <= Imin && Imin <= 127 && -128 <= Imax && Imax <= 127 &&
            CharArray::full(input, n, A) * store(out_neon, char, Imin) * store(out_neon + 1, char, Imax) *
            store(out_rvv, char, Imin) * store(out_rvv + 1, char, Imax)
    Ensure exists (X0 : Z) (X1 : Z) (Y0 : Z) (Y1 : Z), __return == 1 &&
           outputs_related(X0, Y0) && outputs_related(X1, Y1) &&
           CharArray::full(input@pre, n@pre, A) * store(out_neon@pre, char, X0) * store(out_neon@pre + 1, char, X1) *
           store(out_rvv@pre, char, Y0) * store(out_rvv@pre + 1, char, Y1) */
{
  xnn_s8_rminmax_ukernel__neon_u32_acc2(n, input, out_neon, 0);
  xnn_s8_rminmax_ukernel__rvv_u8v(n, input, out_rvv, 0);
  return compare_outputs2(out_neon, out_rvv);
}
