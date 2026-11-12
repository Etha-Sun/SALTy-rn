/* f32-vcmul: A = impl/f32-vcmul-neon-u8.c    (xnn_f32_vcmul_ukernel__neon_u8,  AArch64 NEON),
 *            B = impl/f32-vcmul-fma3-u16.c   (xnn_f32_vcmul_ukernel__fma3_u16, x86 AVX/FMA3); both unmodified in impl/.
 * Review scope of this file: input domain (Require), observation (Ensure + spec/observation.v), call sequence.
 *   Complex product, split layout: input_a = re[0..n) | im[0..n), input_b likewise, output = re[0..n) | im[0..n),
 *   n = batch / 4 floats per half.
 *   Require: batch != 0, a multiple of 4; each input holds 2n + 3 readable floats; the output is 2n writable floats;
 *            the three buffers are pairwise disjoint (separating conjunction); the two outputs are separate buffers.
 *   Ensure : the NEON output and the FMA3 output are related lane by lane by outputs_related (spec/observation.v):
 *            IEEE numeric equality, or both lanes NaN.
 * The callees' contracts are in proof/bridge/bridge.c (bodies: the unmodified kernels, proved in the lowered units).
 *
 * RESULT (see REPORT.md): this `equivalent` is REFUTED, not proved.  proof/bridge/Cex.v proves, from the two proved
 * kernel contracts, that for n = 16 the outputs are not related (finite inputs: 1 ulp-class rounding difference; and
 * an overflow input: NaN against -Inf).  The FMA3 u16 main loop fuses the second product (fnmadd/fmadd); the NEON
 * kernel rounds every product (vmlsq/vmlaq with the source-level meaning, ledger premise -ffp-contract=off).
 *
 * [VEKTO-C-候选] C1: 2n + 3 readable floats per input (3 floats beyond the batch).  Both kernels load a whole
 *   4-float vector for a 1..3 float tail (XNN_OOB_READS); XNNPACK guarantees XNN_EXTRA_BYTES after every input buffer.
 * [VEKTO-C-018] The specification covers only calls whose buffers are pairwise non-overlapping (separating
 *   conjunction in Require).  In-place calls (output equal to an input) are NOT covered; XNNPACK supports and tests
 *   them, so this is a modelling limit, not a premise given by XNNPACK.
 * No NaN condition (C-017) is imposed: the refutation holds on NaN-free finite inputs (see REPORT.md, P-NaN).
 */
#include "proof/bridge/bridge.c"

int equivalent(size_t batch, const float* input_a, const float* input_b, float* out_n, float* out_f)
/*@ With (A : list fp32) (B : list fp32)
    Require batch != 0 && batch % 4 == 0 && 0 <= (batch >> 2) &&
            Zlength(A) == 2 * (batch >> 2) + 3 && Zlength(B) == 2 * (batch >> 2) + 3 &&
            input_a != 0 && input_b != 0 && out_n != 0 && out_f != 0 &&
            FloatArray::full(input_a, 2 * (batch >> 2) + 3, A) * FloatArray::full(input_b, 2 * (batch >> 2) + 3, B) *
            FloatArray::undef_full(out_n, 2 * (batch >> 2)) * FloatArray::undef_full(out_f, 2 * (batch >> 2))
    Ensure exists (N : list fp32) (F : list fp32),
           __return == 1 && outputs_related(N, F) &&
           FloatArray::full(input_a@pre, 2 * (batch@pre >> 2) + 3, A) * FloatArray::full(input_b@pre, 2 * (batch@pre >> 2) + 3, B) *
           FloatArray::full(out_n@pre, 2 * (batch@pre >> 2), N) * FloatArray::full(out_f@pre, 2 * (batch@pre >> 2), F) */
{
  xnn_f32_vcmul_ukernel__neon_u8(batch, input_a, input_b, out_n, 0);
  xnn_f32_vcmul_ukernel__fma3_u16(batch, input_a, input_b, out_f, 0);
  return 1;
}
