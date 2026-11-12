/* f32-vsqrt: A = impl/src/f32-vsqrt/gen/f32-vsqrt-aarch64-neon-sqrt.c (kernels u4, u8, u16),
 *            B = impl/src/f32-vsqrt/gen/f32-vsqrt-avx-sqrt.c (kernels u8, u16, u32); both unmodified in impl/.
 * Review scope of this file: input domain (Require), observation (Ensure + spec/observation.v), call sequence.
 *   Require: batch != 0, a multiple of 4 (a whole number of floats), batch/4 + 3 floats readable at input;
 *            six distinct writable float arrays of batch/4 floats; the AVX mask table in its environment state.
 *   Ensure : every NEON output is related to every AVX output by outputs_related (spec/observation.v):
 *            lane-wise IEEE numeric equality, or both lanes NaN.
 * The callees' contracts are in proof/bridge/bridge.c (bodies: the unmodified kernels, proved in the lowered units).
 *
 * [VEKTO-C-候选] C1: batch/4 + 3 readable floats at input (3 floats beyond the batch).  The NEON kernels load a whole
 *   float32x4_t for a 1..3 float tail (vld1q_f32, XNN_OOB_READS), so they read up to 3 floats past the batch.  XNNPACK
 *   guarantees XNN_EXTRA_BYTES (>= 16 bytes) after every input buffer.  Without C1 the NEON kernels read out of bounds
 *   (undefined behaviour); the AVX kernels read exactly the batch (maskload does not fault on masked lanes).
 * Original comparison without C1: NEON and AVX agree on every input value; only the out-of-bounds read of the NEON
 * tail is outside the contract of the AVX kernels (see REPORT.md).
 */
#include "proof/bridge/bridge.c"

int equivalent(size_t batch, const float* input, float* out_n4, float* out_n8, float* out_n16,
               float* out_a8, float* out_a16, float* out_a32)
/*@ With (A : list fp32)
    Require batch != 0 && 0 <= batch && batch % 4 == 0 && Zlength(A) == (batch >> 2) + 3 &&
            input != 0 && out_n4 != 0 && out_n8 != 0 && out_n16 != 0 &&
            out_a8 != 0 && out_a16 != 0 && out_a32 != 0 &&
            FloatArray::full(input, (batch >> 2) + 3, A) *
            FloatArray::undef_full(out_n4, (batch >> 2)) * FloatArray::undef_full(out_n8, (batch >> 2)) *
            FloatArray::undef_full(out_n16, (batch >> 2)) * FloatArray::undef_full(out_a8, (batch >> 2)) *
            FloatArray::undef_full(out_a16, (batch >> 2)) * FloatArray::undef_full(out_a32, (batch >> 2)) *
            IntArray::full(mask_table_avx_f32, 14, avx_mask_table)
    Ensure exists (N4 : list fp32) (N8 : list fp32) (N16 : list fp32) (A8 : list fp32) (A16 : list fp32) (A32 : list fp32),
           __return == 1 &&
           outputs_related(N4, A8) && outputs_related(N4, A16) && outputs_related(N4, A32) &&
           outputs_related(N8, A8) && outputs_related(N8, A16) && outputs_related(N8, A32) &&
           outputs_related(N16, A8) && outputs_related(N16, A16) && outputs_related(N16, A32) &&
           FloatArray::full(input@pre, (batch@pre >> 2) + 3, A) *
           FloatArray::full(out_n4@pre, (batch@pre >> 2), N4) * FloatArray::full(out_n8@pre, (batch@pre >> 2), N8) *
           FloatArray::full(out_n16@pre, (batch@pre >> 2), N16) * FloatArray::full(out_a8@pre, (batch@pre >> 2), A8) *
           FloatArray::full(out_a16@pre, (batch@pre >> 2), A16) * FloatArray::full(out_a32@pre, (batch@pre >> 2), A32) *
           IntArray::full(mask_table_avx_f32, 14, avx_mask_table) */
{
  xnn_f32_vsqrt_ukernel__aarch64_neon_sqrt_u4(batch, input, out_n4, 0);
  xnn_f32_vsqrt_ukernel__aarch64_neon_sqrt_u8(batch, input, out_n8, 0);
  xnn_f32_vsqrt_ukernel__aarch64_neon_sqrt_u16(batch, input, out_n16, 0);
  xnn_f32_vsqrt_ukernel__avx_sqrt_u8(batch, input, out_a8, 0);
  xnn_f32_vsqrt_ukernel__avx_sqrt_u16(batch, input, out_a16, 0);
  xnn_f32_vsqrt_ukernel__avx_sqrt_u32(batch, input, out_a32, 0);
  return 1;
}
