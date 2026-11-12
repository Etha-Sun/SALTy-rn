/* f32-vexp rational-3-2-div: NEON A  versus  FMA3 B_fixed.
 *   A       = impl/src/f32-vexp/gen/f32-vexp-neon-rational-3-2-div.c  (xnn_f32_vexp_ukernel__neon_rational_3_2_div_u16), unmodified.
 *   B_fixed = variants/fixed/f32-vexp-fma3-rational-3-2-div.fixed.c   (xnn_f32_vexp_ukernel__fma3_rational_3_2_div_u32):
 *             the ORIGINAL impl/src/f32-vexp/gen/f32-vexp-fma3-rational-3-2-div.c plus variants/b_fixed.patch (operand order of the clamp).
 *
 * MAIN RESULT OF THE PACKAGE (not this file): the ORIGINAL kernels A and B are NOT equivalent.  They differ exactly on NaN
 * inputs (A returns NaN, B returns +0.0: _mm256_max_ps/_mm256_min_ps return the second operand on NaN and the original clamp
 * has the variable first); registered as XNN-005.  The check script reproduces it on the original kernels (QEMU/host) and proves
 * it at lane level.  This file is the CONDITIONAL result A == B_fixed.
 *
 * Review scope: input domain (Require), observation (Ensure + spec/observation.v), call sequence.
 *   Require: batch = 4*n, 0 < n; the input array has n + 3 readable floats; the two output buffers are writable, n floats each,
 *            and the three memory blocks are pairwise disjoint (separating conjunction).  The input VALUES are unrestricted
 *            (NaN, Inf, subnormals included).
 *   Ensure : each output lane of A is related (spec/observation.v: equal as binary32, or both NaN) to the same lane of B_fixed.
 * Conditions beyond the XNNPACK domain of both kernels:
 *   [VEKTO-V-候选] the FMA3 kernel is the variant B_fixed (program change; see variants/b_fixed.patch); the input domain is NOT shrunk.
 *   [VEKTO-C-候选] C2: three floats beyond the input are readable.  A's tail uses a full vld1q_f32 (XNN_OOB_READS: callers must
 *                  provide this slack, the extra lanes are discarded).  B only needs n floats; it is proved on the same larger array.
 *   [VEKTO-C-018]  the input and the two outputs do not overlap (in-place calls are not covered; user decision P-alias).
 * Environment premise (not an input restriction): `mask_table_avx_f32` is the file-scope `static const` table of
 *   f32-avx-base.h; QCP gives no resource for it at function entry, so the contract states it (its contents are fixed by the
 *   C initialiser and checked against impl/ by check.py).  Float environment: x86 MXCSR RNE, DAZ/FTZ off; AArch64 FPCR.RMode=RN,
 *   FZ=0, DN=0 (ledger.json).
 */
#include "impl/src/f32-vexp/gen/f32-vexp-neon-rational-3-2-div.c"
#include "variants/fixed/f32-vexp-fma3-rational-3-2-div.fixed.c"

/*@ Import Coq Require Import VektoSpec.Observation */
/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
               (FloatArray::undef_full : Z -> Z -> Assertion)
               (IntArray::full : Z -> Z -> list Z -> Assertion)
               (avx_mask_table : list Z)
               (lanes_related : Z -> list fp32 -> list fp32 -> Prop) */
void equivalent(size_t batch, const float* input, float* out_neon, float* out_x86)
/*@ With (n : Z) (A : list fp32)
    Require batch % 4 == 0 && batch / 4 == n && (batch >> 2) == n && 0 < n && n <= 2305843009213693951 && input != 0 && out_neon != 0 && out_x86 != 0 &&
            Zlength(A) == n + 3 &&
            FloatArray::full(input, n + 3, A) * FloatArray::undef_full(out_neon, n) * FloatArray::undef_full(out_x86, n) *
            IntArray::full(mask_table_avx_f32, 14, avx_mask_table)
    Ensure exists (X : list fp32) (Y : list fp32), lanes_related(n, X, Y) &&
           FloatArray::full(input@pre, n + 3, A) * FloatArray::full(out_neon@pre, n, X) * FloatArray::full(out_x86@pre, n, Y) *
           IntArray::full(mask_table_avx_f32, 14, avx_mask_table) */
{
  xnn_f32_vexp_ukernel__neon_rational_3_2_div_u16(batch, input, out_neon, 0);
  xnn_f32_vexp_ukernel__fma3_rational_3_2_div_u32(batch, input, out_x86, 0);
}
