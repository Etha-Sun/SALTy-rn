/* x8-lut: A = impl/x8-lut-avx2-u128.c (XNNPACK source), B = impl/x8-lut-rvv-u8v.c, C = impl/x8-lut-hvx-vlut32-u128.c.
 * Review scope of this file: input domain (Require), observation (Ensure), call sequence.
 *   Require: batch > 0; input readable for N >= round-up(batch, 128) bytes; table (256 bytes) readable;
 *            output_a/output_b/output_c writable for batch bytes (distinct, disjoint).
 *   Ensure : the AVX2 output equals the RVV output and the HVX output, bytewise (spec/observation.v).
 * Contracts of the three kernels live in proof/bridge/bridge.c.
 */
#include "proof/bridge/bridge.c"
/*@ Import Coq Require Import Spec.Observation */
/*@ Extern Coq (outputs_related : list Z -> list Z -> Prop) */
/*@ include strategies "avx2.strategies" */
/*@ include strategies "mod1.strategies" */

/* [VEKTO-C-候选] C3: N >= round-up(batch,128). The HVX kernel loads whole 128-byte vectors (XNN_OOB_READS);
 *   XNNPACK guarantees XNN_EXTRA_BYTES = 128 on Hexagon (include/xnnpack.h), which implies N >= batch + 127.
 *   (C1, the AVX2 extent round-up(batch,16), is subsumed.)
 * [VEKTO-C-候选] C2: table % 16 == 0. The AVX2 kernel loads the table with _mm_load_si128 (aligned);
 *   XNNPACK allocates lookup tables with xnn_allocate_simd_memory (alignment >= 64) and
 *   test/lut-microkernel-tester.h uses XNN_ALIGN(64).
 * Original non-equivalence conclusions without C1-C3: out-of-bounds reads / misaligned load (undefined behaviour).
 * [VEKTO-C-018] The input and the three output buffers are pairwise disjoint (separating conjunction above);
 *   in-place calls (output aliasing the input) are NOT covered. This is a modelling limitation, not an
 *   XNNPACK precondition: XNNPACK supports and tests in-place use.
 */
/* Call order: RVV last. Its contract takes exactly batch bytes of input (tail-exact kernel); the caller's
 * N-byte input array is split for it and merged back only at return. */
int equivalent(size_t batch, const uint8_t *input, const uint8_t *table,
               uint8_t *output_a, uint8_t *output_b, uint8_t *output_c)
/*@ With (N : Z) (A : list Z) (TB : list Z)
    Require 0 < batch && batch <= N && N <= 9223372036854775807 &&
            N >= (batch + 127) / 128 * 128 && Zlength(A) == N &&
            input != 0 && output_a != 0 && output_b != 0 && output_c != 0 &&
            table % 16 == 0 &&
            UCharArray::full(input, N, A) * UCharArray::full(table, 256, TB) *
            UCharArray::undef_full(output_a, batch) * UCharArray::undef_full(output_b, batch) *
            UCharArray::undef_full(output_c, batch)
    Ensure exists (LA : list Z) (LB : list Z) (LC : list Z), __return == 1 &&
           outputs_related(LA, LB) && outputs_related(LA, LC) &&
           UCharArray::full(input, N, A) * UCharArray::full(table, 256, TB) *
           UCharArray::full(output_a, batch, LA) * UCharArray::full(output_b, batch, LB) *
           UCharArray::full(output_c, batch, LC) */
{
  xnn_x8_lut_ukernel__avx2_u128(batch, input, output_a, table);
  xnn_x8_lut_ukernel__hvx_vlut32_u128(batch, input, output_c, table);
  xnn_x8_lut_ukernel__rvv_u8v(batch, input, output_b, table);
  return 1;
}
