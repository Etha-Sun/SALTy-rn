/* E3-36 f32-vcopysign: NEON u8 (AArch64) versus AVX u16 (x86) versus HVX u128 (Hexagon v66, 128-byte vectors), whole kernels
 * as selected by src/configs/binary-elementwise-config.c (lines 583, 601, 630).
 *
 * The three original kernels are run on the same input; the outputs must agree bit for bit (spec/observation.v: identical 32-bit
 * patterns, NaN payload and the sign of zero included).  copysign is a pure bit operation, so equality is expected.
 *
 * Input domain: the XNNPACK preconditions of the kernels (batch != 0, batch % sizeof(float) == 0, non-null pointers, batch/4
 * writable floats per output).
 *
 * [VEKTO-C-016] (conditions register C-016) mag and sign are required to have batch/4 + 31 readable floats.  All three kernels are
 * declared XNN_OOB_READS; the guarantee of include/xnnpack.h:28-32 (XNN_EXTRA_BYTES) is per ISA:
 *   NEON  XNN_EXTRA_BYTES = 16  -> +3 floats within 16 bytes
 *   AVX   XNN_EXTRA_BYTES = 16  -> +7 floats within 16 bytes (a bound for the 8-lane tail; the kernel masks the lanes beyond)
 *   HVX   XNN_EXTRA_BYTES = 128 -> +31 floats within 128 bytes (the 32-lane tail load)
 * This shared spec takes the union (31): it is the guarantee of the widest kernel; the NEON and AVX kernels are proved under it.
 *
 * [VEKTO-C-018] (conditions register C-018) the buffers mag, sign, output_neon, output_avx, output_hvx are pairwise disjoint
 * (separating conjunction).  In-place calls (an output equal to an input) are NOT covered by this specification.
 *
 * [VEKTO-C-环境] the AVX kernel reads the file-scope constant table mask_table_avx_f32[14] of f32-avx-base.h (-1 x7, 0 x7); it is
 * part of the AVX kernel contract and hence of this contract (read-only, returned unchanged).  The gate checks the table literal.
 *
 * Environment premises (ledger.json): AArch64 FPCR.RMode = RN, FZ = 0; x86 MXCSR RNE, DAZ/FTZ off; HVX __HVX_ARCH__ 66 with
 * 128-byte vectors. */
#include "src/f32-vcopysign/gen/f32-vcopysign-neon.c"
#include "src/f32-vcopysign/gen/f32-vcopysign-avx.c"
#include "src/f32-vcopysign/gen/f32-vcopysign-hvx.c"

/*@ Import Coq Require Import VektoSpec.Observation */
/*@ Import Coq Require Import AvxX.AvxLists */
/*@ Extern Coq (outputs_related : list fp32 -> list fp32 -> Prop) (avx_mask_table : list Z) */

void equivalent(
    size_t batch,
    const float* mag,
    const float* sign,
    float* output_neon,
    float* output_avx,
    float* output_hvx,
    const struct xnn_f32_default_params* params)
/*@ With (M:list fp32) (S:list fp32)
 Require 0 < batch && batch % 4 == 0 && mag != 0 && sign != 0 && output_neon != 0 && output_avx != 0 && output_hvx != 0 &&
 FloatArray::full(mag,(batch >> 2)+31,M) * FloatArray::full(sign,(batch >> 2)+31,S) *
 FloatArray::undef_full(output_neon,(batch >> 2)) * FloatArray::undef_full(output_avx,(batch >> 2)) * FloatArray::undef_full(output_hvx,(batch >> 2)) *
 IntArray::full(mask_table_avx_f32, 14, avx_mask_table)
 Ensure exists (R1:list fp32) (R2:list fp32) (R3:list fp32),
 outputs_related(R1,R2) && outputs_related(R1,R3) &&
 FloatArray::full(mag@pre,(batch@pre >> 2)+31,M) * FloatArray::full(sign@pre,(batch@pre >> 2)+31,S) *
 FloatArray::full(output_neon@pre,(batch@pre >> 2),R1) * FloatArray::full(output_avx@pre,(batch@pre >> 2),R2) * FloatArray::full(output_hvx@pre,(batch@pre >> 2),R3) *
 IntArray::full(mask_table_avx_f32, 14, avx_mask_table) */
{
  xnn_f32_vcopysign_ukernel__neon_u8(batch, mag, sign, output_neon, params);
  xnn_f32_vcopysign_ukernel__avx_u16(batch, mag, sign, output_avx, params);
  xnn_f32_vcopysign_ukernel__hvx_u128(batch, mag, sign, output_hvx, params);
}
