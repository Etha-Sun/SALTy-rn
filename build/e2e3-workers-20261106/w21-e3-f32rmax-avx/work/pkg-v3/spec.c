/* f32-rmax: A = impl/f32-rmax-neon-u16-acc4.c::xnn_f32_rmax_ukernel__neon_u16_acc4 (AArch64 NEON),
 *           B = impl/f32-rmax-avx-u32-acc4.c::xnn_f32_rmax_ukernel__avx_u32_acc4 (x86-64 AVX, VEX 256-bit).
 * Both are the unmodified XNNPACK 867d5a34 sources; the output cell is also the initial maximum (output[0]).
 * Review scope of this file: input domain (Require), observation (Ensure), call sequence.
 *   Require: batch (in bytes, as both kernels take it) is non-zero and a multiple of 4 (the kernels' own asserts);
 *            input has batch/4 readable floats X; out_neon and out_avx are two further distinct writable float cells,
 *            both holding the same initial maximum Init (the separating conjunction makes the three objects disjoint).
 *   Ensure : the two output cells are related by outputs_related (spec/observation.v: numerically equal -- so +0.0 and
 *            -0.0 are equal -- or both NaN).
 * Callee contracts and the comparator: proof/bridge/bridge.c and proof/c/RmaxCmp/comparator.c.  The gate
 * (proof/check.py) proves every callee body (kernels, comparator, helper functions) or takes it from the reviewed
 * intrinsic contract libraries.  Environment premises: x86 MXCSR RNE with DAZ/FTZ off; AArch64 FPCR.RMode = RN, FZ = 0,
 * DN = 0 (ledger.json).
 *
 * The ORIGINAL kernels are NOT equivalent: with a NaN in Init or X they differ (witness: batch = 4, X = [1.0],
 * Init = NaN: NEON writes NaN (fmax propagates NaN), AVX writes 1.0 (MAXPS returns its second operand when either
 * operand is a NaN: the broadcast of the input element); proof/bridge/Cex/Cex.v, logs/diff_kernels.json).
 * The Require below contains the following added condition (the equivalence proved here is therefore NARROWER than
 * the original specification "the two kernels agree"):
 */
/* [VEKTO-C-017] no_nan(Init) && no_nan_list(X, batch >> 2): neither the initial maximum nor any input element is a NaN.
 *   Basis (LESSONS L1): neither kernel has NaN handling; NEON FMAX propagates a NaN while x86 MAXPS/MAXSS return their
 *   second operand when either operand is a NaN, so the NaN behaviour of the AVX kernel depends on operand position
 *   and is lost or kept depending on where the NaN sits in the data.  There is no simple fix: swapping the operands
 *   only makes a NaN sticky in the accumulator and loses an incoming NaN; a faithful NaN-propagating AVX maximum
 *   needs additional compare/blend instructions.  XNNPACK's own test (test/rminmax.cc:62: reference = std::max over
 *   the inputs and over output[0]) draws every input and the initial value from DatatypeGenerator<float>
 *   (src/xnnpack/buffer.h:973-978), which flushes NaN to 0, so NaN is outside the tested domain.
 *   Supervisor ruling P-NaN (NaN divergence is one error family, XNN-005): adopt C-017; the original
 *   inequivalence stays the main result. */
#include "spec/observation.h"

int equivalent(size_t batch, const float *input, float *out_neon, float *out_avx)
/*@ With (X: list fp32) (Init: fp32)
    Require 0 < batch && batch % 4 == 0 && batch <= 18446744073709551615 &&
            input != 0 && out_neon != 0 && out_avx != 0 &&
            no_nan(Init) && no_nan_list(X, (batch >> 2)) && Zlength(X) == (batch >> 2) &&
            FloatArray::full(input, (batch >> 2), X) * store(out_neon, float, Init) * store(out_avx, float, Init)
    Ensure exists (L: fp32) (R: fp32), __return == 1 && outputs_related(L, R) &&
           FloatArray::full(input@pre, (batch@pre >> 2), X) *
           store(out_neon@pre, float, L) * store(out_avx@pre, float, R) */
{
  struct xnn_f32_default_params params;
  params.unused = 0;
  xnn_f32_rmax_ukernel__neon_u16_acc4(batch, input, out_neon, &params);
  xnn_f32_rmax_ukernel__avx_u32_acc4(batch, input, out_avx, &params);
  return compare_outputs(out_neon, out_avx);
}
