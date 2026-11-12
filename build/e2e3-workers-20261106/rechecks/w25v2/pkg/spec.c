/* E3-26: qs8-vadd-minmax-neon-ld64-u32.c (AArch64 NEON) versus qs8-vadd-minmax-avx2-mul32-ld64-u16.c (x86 AVX2), whole kernels.
 *
 * Both original XNNPACK kernels (impl/, unmodified) are run on the same inputs and the same params; the written int8 outputs
 * must agree byte for byte (spec/observation.v: equality; the data is integer-only, no NaN/rounding mode involved).
 * Input domain: XNNPACK preconditions of both kernels (batch != 0, batch % sizeof(int8_t) == 0, non-null pointers,
 * batch writable output bytes per output) with the two inputs and the two outputs pairwise disjoint (separating conjunction).
 *
 * [VEKTO-C-018] The spec covers only calls whose input and output buffers are pairwise disjoint.  In-place calls (an output equal
 *   to an input) and a == b read aliasing are NOT covered.  This is a modelling limitation, not a precondition guaranteed by
 *   XNNPACK (XNNPACK supports and tests in-place use).  Both kernels load each block before storing it, so exact in-place is
 *   expected to be safe, but it is not proved here (user decision P-alias, 2026-11-09).
 *
 * [VEKTO-C-候选] 1. Both kernels read round_up(batch, 8) bytes from each input (NEON: whole 8-lane vld1_s8 in the tail; AVX2:
 *   whole 8-byte _mm_loadl_epi64 in the tail) and are declared XNN_OOB_READS; the input arrays are required to have
 *   (batch + 7) / 8 * 8 readable bytes.  Without it the kernels' own memory access is undefined.  Output: exactly batch bytes written.
 * [VEKTO-C-候选] 2. The params satisfy the image of xnn_init_qs8_add_minmax_scalar_params (src/microparams-init.c lines 896-925, asserts):
 *   12 <= shift <= 30, |a_multiplier| <= 2^21, |b_multiplier| <= 2^21,
 *   bias == 2^(shift-1) - a_multiplier * a_zero_point - b_multiplier * b_zero_point.  zero points / output_min / output_max are
 *   int8 and output_zero_point is int16 by the field types.  Basis: the NEON kernel computes (acc + 2^(shift-1)) >> shift exactly
 *   (vrshl, 32-bit acc without the bias), the AVX2 kernel computes the 32-bit wrapping (bias + a*am + b*bm) >> shift; they agree
 *   exactly when the init image holds (Coq: proof/bridge/ElemBridge.v neon_avx_elem_eq) and differ outside it: difftest/cex.json holds
 *   single-relaxation counterexamples for |multiplier| > 2^21, bias != init value and shift = 0 (reproduced by gate G13 on the original
 *   kernels); 0 mismatches inside the image.  NOTE: for shift in 1..11 and shift = 31 (all other conditions kept) 60 random records each
 *   showed NO difference, so the shift bounds 12 <= shift <= 30 are stricter than the evidence requires (see REPORT.md).
 *   Caveat: the operator API does not re-validate these (the asserts may be compiled out in release builds), so the original A != B result
 *   outside this image is kept as the main result in REPORT.md.
 * Environment premises (ledger.json): AArch64 FPCR.RMode = RN, FZ = 0 (not used by integer code); x86 MXCSR RNE, DAZ/FTZ off (not used). */
#include "impl/qs8-vadd-minmax-neon-ld64-u32.c"
#include "impl/qs8-vadd-minmax-avx2-mul32-ld64-u16.c"

/*@ Import Coq Require Import VektoSpec.Observation */
/*@ Extern Coq (outputs_related : list Z -> list Z -> Prop) */

void equivalent(
    size_t batch,
    const int8_t* input_a,
    const int8_t* input_b,
    int8_t* output_neon,
    int8_t* output_avx,
    const struct xnn_qs8_add_minmax_params* params)
/*@ With (A:list Z) (B:list Z) (azp:Z) (bzp:Z) (bias:Z) (am:Z) (bm:Z) (shift:Z) (ozp:Z) (omin:Z) (omax:Z)
 Require 0 < batch && batch <= 9223372036854775807 && input_a != 0 && input_b != 0 && output_neon != 0 && output_avx != 0 &&
 12 <= shift && shift <= 30 && -2097152 <= am && am <= 2097152 && -2097152 <= bm && bm <= 2097152 &&
 bias == (1 << (shift - 1)) - am * azp - bm * bzp &&
 store(&(params->scalar.a_zero_point),char,azp) * store(&(params->scalar.b_zero_point),char,bzp) *
 store(&(params->scalar.bias),int,bias) * store(&(params->scalar.a_multiplier),int,am) *
 store(&(params->scalar.b_multiplier),int,bm) * store(&(params->scalar.shift),int,shift) *
 store(&(params->scalar.output_zero_point),short,ozp) * store(&(params->scalar.output_min),char,omin) *
 store(&(params->scalar.output_max),char,omax) *
 CharArray::full(input_a,(batch+7)/8*8,A) * CharArray::full(input_b,(batch+7)/8*8,B) *
 CharArray::undef_full(output_neon,batch) * CharArray::undef_full(output_avx,batch)
 Ensure exists (R1:list Z) (R2:list Z),
 outputs_related(R1,R2) &&
 store(&(params->scalar.a_zero_point),char,azp) * store(&(params->scalar.b_zero_point),char,bzp) *
 store(&(params->scalar.bias),int,bias) * store(&(params->scalar.a_multiplier),int,am) *
 store(&(params->scalar.b_multiplier),int,bm) * store(&(params->scalar.shift),int,shift) *
 store(&(params->scalar.output_zero_point),short,ozp) * store(&(params->scalar.output_min),char,omin) *
 store(&(params->scalar.output_max),char,omax) *
 CharArray::full(input_a,(batch+7)/8*8,A) * CharArray::full(input_b,(batch+7)/8*8,B) *
 CharArray::full(output_neon,batch,R1) * CharArray::full(output_avx,batch,R2) */
{
  xnn_qs8_vadd_minmax_ukernel__neon_ld64_u32(batch, input_a, input_b, output_neon, params);
  xnn_qs8_vadd_minmax_ukernel__avx2_mul32_ld64_u16(batch, input_a, input_b, output_avx, params);
}
