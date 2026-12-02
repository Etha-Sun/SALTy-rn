/* x64 transposec: AVX 4x4 reuse-multi (x86, source) versus the strided-segment RVV target (target).
 * Both kernels run on the same input with the same block parameters into two separate output buffers; the outputs must be
 * related under spec/observation.v (outputs_related): same size, equal on every output byte that a transpose writes
 * (output byte k = j*os + r is written iff j < block_width and r/2 < block_height).
 * Input domain = the XNNPACK preconditions of both kernels (xt_strideok(8, w, h, s) == 1 iff w == 1 || 8*h <= s) plus
 *   [VEKTO-C-022] block_width >= 1 and block_height >= 1;
 *   [VEKTO-C-024] PI + nin, PA + nout, PB + nout <= UINT64_MAX (no address wrap);
 *   [VEKTO-C-026] the input is readable for nin = (block_height-1)*input_stride + 8*block_width bytes (AVX maskload reads only the active lanes; the RVV target reads exactly these bytes);
 *   [VEKTO-C-031] nin <= INT64_MAX;
 *   vsl_ok(XT_N, vf): vf models vsetvl of RVV 1.0 for SEW = 64, LMUL = 1 and VLEN = 64 * XT_N (non-deterministic, library model).
 * The input and the two outputs are pairwise disjoint (separating conjunction).
 * Environment premises: ledger.json. */
/*@ Import Coq Require Import VektoSpec.Observation */
/*@ Import Coq Require Import XtLib.XtBaseE */
/*@ Import Coq Require Import XtLib.XtDefs */
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Extern Coq (outputs_related : Z -> Z -> Z -> Z -> list Z -> list Z -> Prop)
               (xt_nin_rows : Z -> Z -> Z -> Z)
                              (xt_nout : Z -> Z -> Z -> Z -> Z)
               (xt_strideok : Z -> Z -> Z -> Z -> Z)
               (vsl_ok : Z -> (Z -> Z) -> Prop) */
void equivalent(
    const uint64_t* input,
    uint64_t* output_a,
    uint64_t* output_b,
    size_t input_stride,
    size_t output_stride,
    size_t block_width,
    size_t block_height)
/*@ With (IN : list Z) (OLD1 : list Z) (OLD2 : list Z) (BW : Z) (BH : Z) (IS : Z) (OS : Z) (PI : Z) (PA : Z) (PB : Z) (vf : Z -> Z)
    Require input == PI && output_a == PA && output_b == PB && input_stride == IS && output_stride == OS &&
            block_width == BW && block_height == BH &&
            1 <= BW && 1 <= BH && xt_strideok(8, BW, BH, OS) == 1 && xt_strideok(8, BH, BW, IS) == 1 && vsl_ok(XT_N, vf) &&
            0 <= PI && PI + xt_nin_rows(BH, IS, 8 * BW) <= 18446744073709551615 &&
            xt_nin_rows(BH, IS, 8 * BW) <= 9223372036854775807 &&
            0 <= PA && PA + xt_nout(8, BW, BH, OS) <= 18446744073709551615 &&
            0 <= PB && PB + xt_nout(8, BW, BH, OS) <= 18446744073709551615 &&
            UCharArray::full(PI, xt_nin_rows(BH, IS, 8 * BW), IN) * UCharArray::full(PA, xt_nout(8, BW, BH, OS), OLD1) *
            UCharArray::full(PB, xt_nout(8, BW, BH, OS), OLD2)
    Ensure exists (R1 : list Z) (R2 : list Z),
            outputs_related(8, BW, BH, OS, R1, R2) &&
            UCharArray::full(PI, xt_nin_rows(BH, IS, 8 * BW), IN) * UCharArray::full(PA, xt_nout(8, BW, BH, OS), R1) *
            UCharArray::full(PB, xt_nout(8, BW, BH, OS), R2) */
{
  xnn_x64_transposec_ukernel__4x4_reuse_multi_avx(input, output_a, input_stride, output_stride, block_width, block_height);
  xnn_x64_transposec_ukernel__vlx4_rvv(input, output_b, input_stride, output_stride, block_width, block_height);
}
