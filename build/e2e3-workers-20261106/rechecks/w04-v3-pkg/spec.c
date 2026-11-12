/* s8-rmax: A = impl/s8-rmax-neon-u32-acc2.c (NEON, original); B = variants/s8-rmax-rvv-u8v.fixed.c, the repaired variant V-006 of
 * impl/s8-rmax-rvv-u8v.c (one line: __riscv_vmax -> __riscv_vmax_vv_i8m8_tu, see variants/b_fixed.patch).  The ORIGINAL B is NOT
 * equivalent to A (XN-003); proof/check.py reproduces that on QEMU (gate original_counterexample).
 * Review scope: input domain (Require), observation (Ensure + spec/observation.v), call sequence.
 *   Require: 0 < n <= 2^63-1 (ptrdiff-representable object size); the n input bytes are readable;
 *            out_neon and out_rvv are distinct writable int8 cells, both holding the same initial value
 *            Init (the reduction accumulates onto output[0]); every int8 value is allowed for input and Init.
 *   Ensure : the two outputs are related by outputs_related (spec/observation.v: equality).
 * The callees' contracts are in proof/bridge/bridge.c (bodies: unmodified kernels, proved in proof/units/*);
 * the gate in proof/check.py checks that every callee has a proved body with an identical contract.
 * Conditions beyond the original domain: none on the input domain (see ledger.json "conditions";
 * the B-side program variant V-006 is recorded there).
 */
/*@ Import Coq Require Import RmaxSpec.RmaxSpec */
/*@ Import Coq Require Import VektoSpec.Observation */
/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)
               (rmax_values : Z -> Z -> list Z -> Z)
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
  xnn_s8_rmax_ukernel__neon_u32_acc2(n, input, out_neon, 0);
  xnn_s8_rmax_ukernel__rvv_u8v(n, input, out_rvv, 0);
  return compare_outputs(out_neon, out_rvv);
}
