/* Bridge layer of the x8-lut package: callee contracts of the three kernels, stated with the shared
 * function spec lut_list (proof/bridge/LutSpec.v). Each contract is the one proved by proof/check.py
 * on the corresponding kernel unit (the unit's public-contract slot is filled from this file) and the
 * one assumed by spec.c when it calls the kernel.
 *
 * Input extent N: XNN_OOB_READS kernels read whole vectors (ledger.json "conditions"):
 *   AVX2: N >= round-up(batch, 16), table 16-byte aligned (_mm_load_si128)     [VEKTO-C-candidate C1, C2]
 *   RVV : N == batch (vle8/vluxei8 are tail-exact, no out-of-bounds read)
 *   HVX : N >= round-up(batch, 128), table unaligned (HVX_UVector)             [VEKTO-C-candidate C3]
 */
/*@ Import Coq Require Import LutSpec.LutSpec */
/*@ Extern Coq (UCharArray::full : Z -> Z -> list Z -> Assertion)
               (UCharArray::undef_full: Z -> Z -> Assertion)
               (lut_list : list Z -> list Z -> list Z) */
typedef unsigned long long size_t;
typedef unsigned char uint8_t;

void xnn_x8_lut_ukernel__avx2_u128(
    size_t batch,
    const uint8_t* input,
    uint8_t* output,
    const uint8_t* restrict table)
/*@ With (N : Z) (A : list Z) (TB : list Z)
    Require 0 < batch && batch <= N && N <= 9223372036854775807 && N >= (batch + 15) / 16 * 16 &&
            input != 0 && output != 0 && table % 16 == 0 &&
            UCharArray::full(input, N, A) * UCharArray::undef_full(output, batch) *
            UCharArray::full(table, 256, TB)
    Ensure UCharArray::full(input@pre, N, A) * UCharArray::full(table@pre, 256, TB) *
           UCharArray::full(output@pre, batch@pre, lut_list(TB, sublist(0, batch@pre, A))) */;

void xnn_x8_lut_ukernel__rvv_u8v(
    size_t batch,
    const uint8_t* input,
    uint8_t* output,
    const uint8_t* restrict table)
/*@ With (A : list Z) (TB : list Z)
    Require 0 < batch && batch <= 9223372036854775807 && input != 0 && output != 0 &&
            UCharArray::full(input, batch, A) * UCharArray::undef_full(output, batch) *
            UCharArray::full(table, 256, TB)
    Ensure UCharArray::full(input@pre, batch@pre, A) * UCharArray::full(table@pre, 256, TB) *
           UCharArray::full(output@pre, batch@pre, lut_list(TB, A)) */;

void xnn_x8_lut_ukernel__hvx_vlut32_u128(
    size_t batch,
    const uint8_t* input,
    uint8_t* output,
    const uint8_t* restrict table)
/*@ With (N : Z) (A : list Z) (TB : list Z)
    Require 0 < batch && batch <= N && N <= 9223372036854775807 && N >= (batch + 127) / 128 * 128 &&
            input != 0 && output != 0 &&
            UCharArray::full(input, N, A) * UCharArray::undef_full(output, batch) *
            UCharArray::full(table, 256, TB)
    Ensure UCharArray::full(input@pre, N, A) * UCharArray::full(table@pre, 256, TB) *
           UCharArray::full(output@pre, batch@pre, lut_list(TB, sublist(0, batch@pre, A))) */;
