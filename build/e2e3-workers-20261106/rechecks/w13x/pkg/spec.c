/* E3-01: f32-vtanh-neon-rational-9-8-div-u16 (AArch64 NEON) versus f32-vtanh-fma3-rational-9-8-div-u16 (x86 FMA3), whole kernels.
 *   A = impl/src/f32-vtanh/gen/f32-vtanh-neon-rational-9-8-div.c   B = impl/src/f32-vtanh/gen/f32-vtanh-fma3-rational-9-8-div.c
 *   (both unmodified in impl/).
 *
 * Review scope of this file: input domain (Require), observation (Ensure + spec/observation.v), call sequence.
 * Both original XNNPACK kernels are run on the same input; the outputs must agree under outputs_related
 * (numeric binary32 equality, or both NaN; spec/observation.v).  `params` is unused by both kernels.
 *   Require: the XNNPACK preconditions of both kernels (batch != 0, batch % sizeof(float) == 0, non-null pointers),
 *            batch/4 + 3 readable floats at input, batch/4 writable floats at each of the two outputs, the AVX mask
 *            table in its environment state.
 *   Ensure : outputs_related(R1, R2) and the input is unchanged.
 * The callees' contracts are in proof/bridge/bridge.c (bodies: the unmodified kernels, proved in the lowered units).
 *
 * [VEKTO-C-018] The input and the two outputs are pairwise disjoint (separating conjunction).  In-place calls
 * (output aliasing input) are NOT covered (不覆盖原地调用); XNNPACK supports them, so this is a modelling limit,
 * not an XNNPACK precondition.
 *
 * [VEKTO-C-候选] C1: batch/4 + 3 readable floats at input (3 floats beyond the batch).  The NEON kernel is declared
 * XNN_OOB_READS and its 1..3-float tail loads a whole 4-lane vector at `input` (xnn_load_tail_f32), i.e. up to 3 floats
 * past batch/4 elements; XNNPACK guarantees XNN_EXTRA_BYTES (>= 16 bytes) after every input buffer of an XNN_OOB_READS
 * kernel and the kernel discards the extra lanes.  Without C1 the NEON kernel's own memory access is undefined, so there is
 * no meaningful equivalence statement.  The original, unconditioned statement is NOT equivalent in this sense: on an
 * input array of exactly batch/4 floats the FMA3 kernel is well defined (masked tail load) while the NEON kernel reads out
 * of bounds (see REPORT.md).  The FMA3 kernel needs only batch/4 floats; it is called on the first batch/4 floats.
 *
 * No NaN condition or variant is needed: the two kernels are bit-identical on all 2^32 inputs (exhaustive differential),
 * and the lane bridge `obs` (bit-equal or both NaN) is proved (proof/bridge/VtanhObs.v).
 * `(batch >> 2) == batch / 4` in Require is implied by 0 < batch (size_t); it is stated only so that QCP's matcher can identify the
 * `batch/4` of the NEON contract with the `batch >> 2` of the FMA3 contract.
 * Environment premises (ledger.json): x86 MXCSR RNE, DAZ/FTZ off; AArch64 FPCR.RMode = RN, FZ = 0, DN = 0. */
#include "proof/bridge/bridge.c"

void equivalent(
    size_t batch,
    const float* input,
    float* output_neon,
    float* output_fma3,
    const struct xnn_f32_default_params* params)
/*@ With (A:list fp32)
 Require 0 < batch && batch % 4 == 0 && (batch >> 2) == batch / 4 && Zlength(A) == (batch >> 2) + 3 &&
 input != 0 && output_neon != 0 && output_fma3 != 0 &&
 FloatArray::full(input,batch/4+3,A) *
 FloatArray::undef_full(output_neon,batch/4) * FloatArray::undef_full(output_fma3,batch/4) *
 IntArray::full(mask_table_avx_f32, 14, avx_mask_table)
 Ensure exists (R1:list fp32) (R2:list fp32),
 outputs_related(R1,R2) &&
 FloatArray::full(input@pre,batch@pre/4+3,A) *
 FloatArray::full(output_neon@pre,batch@pre/4,R1) * FloatArray::full(output_fma3@pre,batch@pre/4,R2) *
 IntArray::full(mask_table_avx_f32, 14, avx_mask_table) */
{
  xnn_f32_vtanh_ukernel__neon_rational_9_8_div_u16(batch, input, output_neon, params);
  xnn_f32_vtanh_ukernel__fma3_rational_9_8_div_u16(batch, input, output_fma3, params);
}
