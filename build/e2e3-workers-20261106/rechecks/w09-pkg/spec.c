/* f32-velu: A = impl/src/f32-velu/gen/f32-velu-avx2-rr1-lut4-p4-perm-u32.c (x86 AVX2, XNNPACK-registered),
 *           B = impl/src/f32-velu/gen/f32-velu-rvv-rr1-lut4-p4-perm-u2v.c (generated RVV target, frozen).
 *   Require: batch = n * 4 bytes, 0 < n; input has n readable floats; two disjoint writable output
 *            buffers of n floats; params prescale/alpha/beta arbitrary floats EXCEPT the candidate
 *            condition below.
 *   Ensure : outputs_related lane-wise (spec/observation.v: identical bits, or both NaN).
 * [VEKTO-C-候选] beta is finite and nonzero.
 *   Basis: with beta in {0, +-Inf, NaN}, x*beta can be NaN for non-NaN x; the final select uses the SIGN BIT
 *   of that NaN (blendv on x86, vmslt on the integer view on RISC-V).  x86 generates the negative default NaN
 *   (0xFFC00000) or propagates beta's NaN sign, RISC-V generates the positive canonical NaN, so the
 *   two kernels pick different branches (counterexample: x = -Inf, beta = 0: A = 0xBF800000, B = 0x7FC00000;
 *   1771 mismatching elements in logs/suite_final.log, class beta_bad).  The original "A != B" conclusion
 *   stays.  XNNPACK never produces such params: xnn_init_f32_elu_scalar_params sets prescale = beta = 1.0f
 *   (src/microparams-init.c:640-649), so the condition excludes no input reachable from XNNPACK.
 *   Empirically the condition is the weakest boundary: 0 mismatches for beta finite nonzero (all prescale/alpha).
 * [VEKTO-C-018] Not covered: in-place calls.  The input and the two output buffers are pairwise disjoint (separating conjunction
 *   in Require); a call with an output aliasing the input is outside this theorem.  XNNPACK supports and tests in-place calls, so this
 *   is a modelling limit, not a precondition XNNPACK guarantees (user decision 2026-11-09, P-alias).
 * [VEKTO-X86-表] The AVX2 kernel reads the 8-entry constant table, which the repository tool (rule R45, v1.14) moves from the
 *   function-local `XNN_ALIGN(32) static const float table[8]` to the file-scope `static const float
 *   qcp_xnn_f32_velu_ukernel__avx2_rr1_lut4_p4_perm_u32_table[8]` (same initializer values, in decimal).  The table is a read-only resource in
 *   Require/Ensure; its initializer is proved equal to xt_table (VektoEluX.EluX86, = elu_table ++ elu_table) by proof/check.py.
 * NaN note (P-NaN, 2026-11-09): outputs are related when bit-identical or both NaN.  The beta condition above is the NaN-class exclusion for
 *   this pair (the select is on the sign of x*beta); no simple fix was found (see REPORT.md), the original A != B result stays.
 * Types: xnn_f32_elu_params is a union in XNNPACK; only its `scalar` member is read or written here, so it is
 *   modelled by the struct of that member (ledger: type_model).
 */
#include "proof/c/EluBridge/float_array_def.h"
#include "spec/observation.h"
/*@ Extern Coq (FloatArray::undef_full : Z -> Z -> Assertion) */
#ifndef VEKTO_ELU_TYPES
#define VEKTO_ELU_TYPES
typedef unsigned long long size_t;
struct xnn_f32_elu_scalar_params { float prescale; float alpha; float beta; };
struct xnn_f32_elu_params { struct xnn_f32_elu_scalar_params scalar; };
const float qcp_xnn_f32_velu_ukernel__avx2_rr1_lut4_p4_perm_u32_table[8];
#endif
/*@ Import Coq Require Import VektoEluX.EluX86 */
/*@ Extern Coq (xt_table : list fp32) */

int equivalent(unsigned long long n, const float *input, float *out_a, float *out_b,
               float prescale, float alpha, float beta)
/*@ With (X: list fp32)
    Require 0 < n && n <= 4611686018427387900 && input != 0 && out_a != 0 && out_b != 0 &&
            beta_candidate_ok(beta) &&
            FloatArray::full(&(qcp_xnn_f32_velu_ukernel__avx2_rr1_lut4_p4_perm_u32_table),8,xt_table) * FloatArray::full(input,n,X) * FloatArray::undef_full(out_a,n) * FloatArray::undef_full(out_b,n)
    Ensure exists (L: list fp32) (R: list fp32), __return == 1 && outputs_related(L,R) &&
           FloatArray::full(&(qcp_xnn_f32_velu_ukernel__avx2_rr1_lut4_p4_perm_u32_table),8,xt_table) * FloatArray::full(input,n,X) * FloatArray::full(out_a,n,L) * FloatArray::full(out_b,n,R) */
{
  struct xnn_f32_elu_params params;
  params.scalar.prescale = prescale; params.scalar.alpha = alpha; params.scalar.beta = beta;
  xnn_f32_velu_ukernel__avx2_rr1_lut4_p4_perm_u32(n * sizeof(float), input, out_a, &params);
  xnn_f32_velu_ukernel__rvv_rr1_lut4_p4_perm_u2v(n * sizeof(float), input, out_b, &params);
  return compare_outputs(n, out_a, out_b);
}
