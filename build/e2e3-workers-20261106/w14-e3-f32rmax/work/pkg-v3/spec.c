/* f32-rmax: A = impl/f32-rmax-neon-u16-acc4.c::xnn_f32_rmax_ukernel__neon_u16_acc4 (AArch64 NEON),
 *           B = impl/f32-rmax-rvv-u8v.c::xnn_f32_rmax_ukernel__rvv_u8v (RISC-V RVV 1.0, LMUL 8, SEW 32).
 * Both are the unmodified XNNPACK 867d5a34 sources; the output cell is also the initial maximum (output[0]).
 * Review scope of this file: input domain (Require), observation (Ensure), call sequence.
 *   Require: batch (in bytes, as both kernels take it) is non-zero and a multiple of 4 (the kernels' own asserts);
 *            input has batch/4 readable floats X; out_neon and out_rvv are two further distinct writable float cells,
 *            both holding the same initial maximum Init (the separating conjunction makes the three objects disjoint);
 *            vmax is the VLMAX (LMUL 8, SEW 32) of a checked VLEN (spec/observation.v::vmax_checked: VLEN 128/256/512)
 *            and vf is ANY legal vsetvl behaviour for it (RVV 1.0 section 6.3, three-segment relation vsl_ok, tail
 *            lanes arbitrary), so the claim holds for every legal implementation choice.
 *   Ensure : the two output cells are related by outputs_related (spec/observation.v: identical bit pattern, or both
 *            NaN; so +0.0 and -0.0 would be different observations).
 * Callee contracts and the comparator: proof/bridge/bridge.c and proof/c/RmaxCmp/comparator.c.  The gate
 * (proof/check.py) proves every callee body (kernels, comparator, helper functions) or takes it from the reviewed
 * intrinsic contract libraries.  Environment premises: RVV frm = RNE; AArch64 FPCR.RMode = RN, FZ = 0, DN = 0 (ledger.json).
 *
 * The ORIGINAL kernels are NOT equivalent: with a NaN in Init or X they differ (witness: batch = 4, X = [1.0],
 * Init = NaN: NEON writes NaN (fmax propagates NaN), RVV writes 1.0 (vfredmax ignores a lone NaN); proof/bridge/Cex/Cex.v,
 * and the gate original_inequivalence_c_level re-runs it on the unmodified kernels under QEMU: proof/lib/cexrun.py).  The Require below contains the following added condition:
 */
/* [VEKTO-C-017] no_nan(Init) && no_nan_list(X, batch >> 2): neither the initial maximum nor any input element is a NaN.
 *   Basis (LESSONS L1): neither kernel has NaN handling; NEON FMAX propagates a NaN while RVV vfmax/vfredmax return
 *   the other operand (IEEE maximumNumber style), so any NaN gives implementation-defined results.  XNNPACK's own
 *   test (test/rminmax.cc:62: reference = std::max over the inputs and over output[0]) draws every input and the
 *   initial value from DatatypeGenerator<float> (src/xnnpack/buffer.h:973-978), which flushes NaN to 0, so NaN is
 *   outside the tested domain; no XNNPACK caller of the f32-rmax ukernel is checked for NaN-freeness here.
 *   Pending supervisor/user ruling at hand-in. */
#include "spec/observation.h"

int equivalent(size_t batch, const float *input, float *out_neon, float *out_rvv)
/*@ With (X: list fp32) (Init: fp32) (vmax: Z) (vf: Z -> Z)
    Require 0 < batch && batch % 4 == 0 && batch <= 18446744073709551615 &&
            input != 0 && out_neon != 0 && out_rvv != 0 &&
            vmax_checked(vmax) && vsl_ok(vmax, vf) &&
            no_nan(Init) && no_nan_list(X, (batch >> 2)) && Zlength(X) == (batch >> 2) &&
            FloatArray::full(input, (batch >> 2), X) * store(out_neon, float, Init) * store(out_rvv, float, Init)
    Ensure exists (L: fp32) (R: fp32), __return == 1 && outputs_related(L, R) &&
           FloatArray::full(input@pre, (batch@pre >> 2), X) *
           store(out_neon@pre, float, L) * store(out_rvv@pre, float, R) */
{
  struct xnn_f32_default_params params;
  params.unused = 0;
  xnn_f32_rmax_ukernel__neon_u16_acc4(batch, input, out_neon, &params);
  xnn_f32_rmax_ukernel__rvv_u8v(batch, input, out_rvv, &params) /*@ where vmax = vmax, vf = vf */;
  return compare_outputs(out_neon, out_rvv);
}
