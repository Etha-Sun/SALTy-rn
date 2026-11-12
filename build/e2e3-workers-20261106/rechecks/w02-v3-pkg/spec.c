/* E3-22 positive control: f32-vlrelu-neon-u8.c (AArch64 NEON) versus f32-vlrelu-avx-u16.c (x86 AVX), whole kernels.
 *
 * Both original XNNPACK kernels (impl/, unmodified) are run on the same input and the same params; the outputs must
 * agree under the observation relation (numeric binary32 equality, or both NaN; spec/observation.v).
 * Review scope of this file: input domain (Require), observation (Ensure + spec/observation.v), call sequence.
 * The callees' contracts are in proof/bridge/bridge.c (bodies: the unmodified kernels, proved in the lowered units).
 *
 * Input domain: the XNNPACK preconditions of both kernels (batch != 0, batch % sizeof(float) == 0, non-null pointers,
 * batch/4 writable output floats per output, slope readable); the input and the two outputs are pairwise disjoint
 * (separating conjunction).
 *
 * [VEKTO-C-候选] The input is required to have batch/4 + 3 readable floats.  The NEON kernel is declared XNN_OOB_READS and
 * its tail loads a whole 4-lane vector at `input` (vld1q_f32), i.e. up to 3 floats past batch/4 elements; XNNPACK's
 * contract for XNN_OOB_READS kernels allows this read (the caller must provide readable memory after the buffer) and
 * discards the extra lanes.  Without this condition the NEON kernel's own memory access is undefined, so there is no
 * meaningful equivalence statement.  The AVX kernel needs only batch/4 floats (masked tail load); the equivalence call
 * hands it the first batch/4 floats of the same array.
 *
 * [VEKTO-C-018] In-place execution is NOT covered: output_neon and output_avx may not alias input, nor each other (the
 * Require has input, output_neon and output_avx as separate resources of a separating conjunction).  XNNPACK supports and
 * tests in-place calls of these kernels, so this is a modelling limitation, not a precondition XNNPACK itself imposes.
 *
 * Environment premises (ledger.json): x86 MXCSR RNE, DAZ/FTZ off; AArch64 FPCR.RMode = RN, FZ = 0, DN = 0.
 */
#include "proof/bridge/bridge.c"

void equivalent(
    size_t batch,
    const float* input,
    float* output_neon,
    float* output_avx,
    const struct xnn_f32_lrelu_params* params)
/*@ With (A : list fp32) (c : fp32)
    Require batch != 0 && 0 <= batch && batch % 4 == 0 && Zlength(A) == (batch >> 2) + 3 &&
            input != 0 && output_neon != 0 && output_avx != 0 &&
            store(&(params->scalar.slope), float, c) *
            FloatArray::full(input, (batch >> 2) + 3, A) *
            FloatArray::undef_full(output_neon, (batch >> 2)) * FloatArray::undef_full(output_avx, (batch >> 2))
    Ensure exists (R1 : list fp32) (R2 : list fp32),
           outputs_related(R1, R2) &&
           store(&(params@pre->scalar.slope), float, c) *
           FloatArray::full(input@pre, (batch@pre >> 2) + 3, A) *
           FloatArray::full(output_neon@pre, (batch@pre >> 2), R1) *
           FloatArray::full(output_avx@pre, (batch@pre >> 2), R2) */
{
  xnn_f32_vlrelu_ukernel__neon_u8(batch, input, output_neon, params);
  xnn_f32_vlrelu_ukernel__avx_u16(batch, input, output_avx, params);
}
