/* f32-vsigmoid: A = impl/f32-vsigmoid-avx-rr2-p5-div-u16.c::xnn_f32_vsigmoid_ukernel__avx_rr2_p5_div_u16 (x86 AVX,
 *               the kernel XNNPACK selects on the consistent-arithmetic path, unary-elementwise-config.c:1968),
 *               B = impl/f32-vsigmoid-rvv-rr2-p5-div-u2v.c::xnn_f32_vsigmoid_ukernel__rvv_rr2_p5_div_u2v
 *               (generated target; same algorithm, constants and operation order; frozen, see ledger.json).
 * Review scope of this file: input domain (Require), observation (Ensure), call sequence.
 *   Require: batch (in bytes, as both kernels take it) is non-zero and a multiple of 4 (the kernels' own asserts);
 *            three buffers: input with batch/4 readable floats (no XNN_OOB_READS: the AVX tail uses maskload and
 *            the RVV loop touches exactly batch/4 lanes), left and right with batch/4 writable floats; the
 *            separating conjunction makes the three buffers pairwise disjoint.
 *   Ensure : both kernels' outputs are related by outputs_related (spec/observation.v: identical bit pattern,
 *            or both NaN; so +0.0 and -0.0 are different observations).
 * Callee contracts and the comparator are in proof/bridge/bridge.c and proof/c/VsigCmp/; the gate
 * (proof/check.py) proves every callee body (kernels at VLEN 128/256/512, comparator) or takes it from the
 * reviewed intrinsic contract library.  The comparator uses the primitive qcp_bits32 (spec = bits_of_fp32,
 * contract-only intrinsic-style primitive with a differential test).
 * Conditions beyond the original domain: none (see ledger.json "conditions").
 */
#include "spec/observation.h"

int equivalent(size_t batch, const float *input, float *left, float *right)
/*@ With (X: list fp32)
    Require batch != 0 && batch % 4 == 0 && batch <= 18446744073709551615 && Zlength(X) == (batch >> 2) &&
            input != 0 && left != 0 && right != 0 &&
            FloatArray::full(input, (batch >> 2), X) *
            FloatArray::undef_full(left, (batch >> 2)) * FloatArray::undef_full(right, (batch >> 2))
    Ensure exists (L: list fp32) (R: list fp32), __return == 1 && outputs_related(L,R) &&
           FloatArray::full(input@pre, (batch@pre >> 2), X) *
           FloatArray::full(left@pre, (batch@pre >> 2), L) * FloatArray::full(right@pre, (batch@pre >> 2), R) */
{
  struct xnn_f32_default_params params;
  params.unused = 0;
  xnn_f32_vsigmoid_ukernel__avx_rr2_p5_div_u16(batch, input, left, &params);
  xnn_f32_vsigmoid_ukernel__rvv_rr2_p5_div_u2v(batch, input, right, &params);
  return compare_outputs(batch >> 2, left, right);
}
