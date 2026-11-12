/* E3-35: x32-transposec 4x4, NEON tbl128 (AArch64) versus SSE (x86), whole kernels.
 *
 * Both original XNNPACK kernels (impl/, byte-identical to benchmark/XNNPACK at 867d5a34) are run on the same input with
 * the same block parameters into two separate output buffers; the outputs must be related under the observation
 * relation spec/observation.v (outputs_related): same size, and equal on every output byte that a transpose writes
 * (output byte k = j*os + r is written iff j < block_width and r/4 < block_height; the padding between 4*block_height and
 * the output stride is never touched and the two buffers may start with different contents).
 *
 * Input domain = the XNNPACK preconditions of both kernels, with xt_strideok(w, h, s) = 1 iff w == 1 || 4*h <= s
 * (XtLib.XtBase, lemma xt_strideok_iff), i.e. exactly the two asserts of the kernels:
 *   assert(block_width == 1 || output_stride >= block_height * sizeof(uint32_t));
 *   assert(block_height == 1 || input_stride >= block_width * sizeof(uint32_t));
 * with the input and the two output buffers pairwise disjoint (separating conjunction), plus the conditions below.
 *
 * [VEKTO-C-022] block_width >= 1 and block_height >= 1.  pthreadpool's 2d_tile_2d passes min(tile, range-start) >= 1 to
 *   the task (src/configs/transpose-config.c:51 tile_size = 32; transpose-nd.c:314-315); the pthreadpool source is not in
 *   the repository, so this is taken from its documented semantics.  With block_width = 0 the kernels read (and, with
 *   the assert off, depend on) bytes outside the logical input: the original NEON / SSE results then differ, see
 *   REPORT.md (differential test, section D) -- kept as the original non-equivalence conclusion for that input.
 * [VEKTO-C-024] PI + nin <= UINT64_MAX and PO + nout <= UINT64_MAX for the input and both outputs: the address one past the
 *   end of an array object exists (C11 6.5.6p8), so no legal C object violates it; it states that QCP's float*/uint8_t*
 *   addition does not wrap.
 * [VEKTO-C-候选 XNN_OOB_READS] The input array is required to be readable for nin = (block_height-1)*input_stride +
 *   16*ceil(block_width/4) bytes: both kernels are declared XNN_OOB_READS and load a whole 16-byte tile row at the last
 *   column group, i.e. up to 12 bytes past the last element of the last row; include/xnnpack.h:28-32 XNN_EXTRA_BYTES
 *   (16 bytes) guarantees they are readable.  Same class as C-015 / C-020 / C-021; needs a number from the supervisor.
 * Environment premises (ledger.json): AArch64 (FPCR irrelevant: the kernels only move data), x86 (MXCSR irrelevant).
 * Not covered: aliasing between input and outputs (separating conjunction). */
#include "impl/x32-transposec-4x4-aarch64-neon-tbl128.c"
#include "impl/x32-transposec-4x4-sse.c"

/*@ Import Coq Require Import VektoSpec.Observation */
/*@ Import Coq Require Import XtLib.XtBase */
/*@ Extern Coq (outputs_related : Z -> Z -> Z -> list Z -> list Z -> Prop)
               (xt_nin : Z -> Z -> Z -> Z)
               (xt_nout : Z -> Z -> Z -> Z)
               (xt_strideok : Z -> Z -> Z -> Z) */

void equivalent(
    const uint32_t* input,
    uint32_t* output_neon,
    uint32_t* output_sse,
    size_t input_stride,
    size_t output_stride,
    size_t block_width,
    size_t block_height)
/*@ With (IN : list Z) (OLD1 : list Z) (OLD2 : list Z) (BW : Z) (BH : Z) (IS : Z) (OS : Z) (PI : Z) (PA : Z) (PB : Z)
    Require input == PI && output_neon == PA && output_sse == PB && input_stride == IS && output_stride == OS &&
            block_width == BW && block_height == BH &&
            1 <= BW && 1 <= BH && xt_strideok(BW, BH, OS) == 1 && xt_strideok(BH, BW, IS) == 1 &&
            0 <= PI && PI + xt_nin(BW, BH, IS) <= (18446744073709551615) &&
            0 <= PA && PA + xt_nout(BW, BH, OS) <= (18446744073709551615) &&
            0 <= PB && PB + xt_nout(BW, BH, OS) <= (18446744073709551615) &&
            UCharArray::full(PI, xt_nin(BW, BH, IS), IN) * UCharArray::full(PA, xt_nout(BW, BH, OS), OLD1) *
            UCharArray::full(PB, xt_nout(BW, BH, OS), OLD2)
    Ensure exists (R1 : list Z) (R2 : list Z),
            outputs_related(BW, BH, OS, R1, R2) &&
            UCharArray::full(PI, xt_nin(BW, BH, IS), IN) * UCharArray::full(PA, xt_nout(BW, BH, OS), R1) *
            UCharArray::full(PB, xt_nout(BW, BH, OS), R2) */
{
  xnn_x32_transposec_ukernel__4x4_aarch64_neon_tbl128(input, output_neon, input_stride, output_stride, block_width, block_height);
  xnn_x32_transposec_ukernel__4x4_sse(input, output_sse, input_stride, output_stride, block_width, block_height);
}
