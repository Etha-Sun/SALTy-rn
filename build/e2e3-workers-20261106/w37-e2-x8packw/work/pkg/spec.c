/* x8-packw-gemm-goi (x8c8): equivalence of the XNNPACK AVX2 packer and its RISC-V Vector target (pinned XNNPACK 867d5a34)

     source  xnn_x8_packw_gemm_goi_ukernel_x8c8__avx2   (x86, AVX2, impl/x8-packw-x8c8-gemm-goi-avx2.c, verbatim)
     target  xnn_x8_packw_gemm_goi_ukernel_x8c8__rvv    (RISC-V Vector, impl/x8-packw-x8c8-gemm-goi-rvv.c, newly written,
                                                         checked at VLEN 128, 256 and 512)

   The only function is `equivalent`: it runs both kernels on the same weights and bias, each into its own packed buffer, and states
   that the two packed buffers are related by outputs_related (spec/observation.v: byte for byte equal).  VLMAX_E8M1 is the number
   of 8-bit lanes of one vector register at the VLEN under test (16, 32 or 64); proof/check.py instantiates this file once per VLEN.
   The kernel contracts that `equivalent` calls are the contracts the kernels are proved against (proof/check.py compares them
   text for text); both state the output as pack_refh(...), the single layout reference of proof/coq/PackwRef.v:
     per group, per block of 8 rows: a 32-byte bias header (8 little-endian words; zeros without bias; with bias only the first
     `rows` words are written in the NC-remainder block), then ceil(kc/8) tiles of 64 bytes (tile kb, row r, byte j =
     w_r[8*kb + j], zero past kc; rows past nc repeat the last valid row), then extra_bytes that are never written.
     NT = g * ceil(nc/8) * (32 + 64*ceil(kc/8) + extra_bytes) - extra_bytes.

   Input domain (conjuncts of Require):
     the asserts of the source: g, nc, kc != 0; nr == 8, kr == 8, sr == 1; weights, packed_weights, params != NULL;
     weights readable for g*nc*kc bytes, bias either NULL or readable for g*nc 32-bit words, each packed buffer writable for NT bytes
       (the exact touched ranges: the kernels have no XNN_OOB_READS and read and write nothing else);
     [VEKTO-C-013] candidate: both packed buffers start with the same contents O0 (observation set-up).  Neither kernel writes
       the extra_bytes gaps nor, when a bias is given, the header words n..7 of an NC-remainder block, so a whole-buffer
       comparison is only meaningful for equal initial contents.
     [VEKTO-C-018] candidate: weights, bias and the two packed buffers are pairwise disjoint (separating conjunction); in-place
       packing is not covered.  Modelling limitation, not an XNNPACK precondition.
     [VEKTO-C-024] candidate (approved 11-17): ob + NT + extra_bytes < 2^64 for each packed buffer (bnd_ok in proof/coq/PackwK.v),
       together with wb + g*nc*kc <= 2^64 and bb + 4*g*nc <= 2^64.  C11 6.5.6p8: pointer arithmetic must not wrap; the source
       executes `out = (int8_t*) ((uintptr_t) out + extra_bytes);` after the last block.
     [VEKTO-C-xpw-align] (signed by the user 2026-11-20): packed_weights % 4 == 0 && extra_bytes % 4 == 0 for the x86 source.
       Class: C-semantics restriction, NOT enforced by XNNPACK.  The source stores 32-bit words through `((uint32_t*) out)[nb]`
       in the NC-remainder block, and `out` is advanced by extra_bytes between blocks; a misaligned uint32_t store is undefined
       behaviour (C11 6.3.2.3p7), so the equivalence is restricted to the inputs on which the C source is defined.  The RVV
       target does not need the condition (byte accesses only); the condition is a conjunct of the contract of the x86 kernel only.
       Evidence: notes/align-evidence.md (no operator or config of the pinned XNNPACK uses this kernel; its tests use 64-byte
       aligned buffers and extra_bytes = 0).
     Type facts (not conditions): pointers and size_t values are non-negative integers (also inside bnd_ok).
     vsl_ok(VLMAX_E8M1, vf): vf is any function the RVV 1.0 vsetvl rules allow (non-deterministic vl, arbitrary tail).
   Original non-equivalence: none; for the inputs of this domain the two kernels are equal (the RVV target was written to be, and
   proof/check.py runs both on a differential suite). */
#include <stddef.h>
#include <stdint.h>

void xnn_x8_packw_gemm_goi_ukernel_x8c8__avx2(size_t g, size_t nc, size_t kc, size_t nr, size_t kr, size_t sr,
                                              const int8_t* weights, const uint32_t* bias, const void* scale,
                                              int8_t* packed_weights, size_t extra_bytes, const void* params);
void xnn_x8_packw_gemm_goi_ukernel_x8c8__rvv(size_t g, size_t nc, size_t kc, size_t nr, size_t kr, size_t sr,
                                             const int8_t* weights, const uint32_t* bias, const void* scale,
                                             int8_t* packed_weights, size_t extra_bytes, const void* params);

void equivalent(size_t g, size_t nc, size_t kc, size_t nr, size_t kr, size_t sr,
                const int8_t* weights, const uint32_t* bias, const void* scale,
                int8_t* out_a, int8_t* out_b, size_t extra_bytes, const void* params)
/*@ With (wb : Z) (X : list Z) (hb : Z) (bb : Z) (Bl : list Z) (oa : Z) (ob : Z) (O0 : list Z)
         (NBv : Z) (BLKv : Z) (NTv : Z) (vf : Z -> Z)
    Require vsl_ok(VLMAX_E8M1, vf) && g != 0 && nc != 0 && kc != 0 && nr == 8 && kr == 8 && sr == 1 &&
            weights != 0 && out_a != 0 && out_b != 0 && params != 0 &&
            weights == wb && out_a == oa && out_b == ob && bias == bb && bias_flag(hb, (size_t)bias) &&
            0 <= extra_bytes &&
            oa % 4 == 0 && extra_bytes % 4 == 0 &&
            NBv == (nc + 7) / 8 && BLKv == 32 + 64 * ((kc + 7) / 8) + extra_bytes && NTv == g * NBv * BLKv - extra_bytes &&
            bnd_ok(X, Bl, O0, wb, oa, bb, hb, g, nc, kc, extra_bytes, NTv, (size_t)bias) &&
            bnd_ok(X, Bl, O0, wb, ob, bb, hb, g, nc, kc, extra_bytes, NTv, (size_t)bias) &&
            Zlength(X) == g * nc * kc && Zlength(Bl) == hb * g * nc && Zlength(O0) == NTv &&
            UCharArray::full(wb, g * nc * kc, X) * UIntArray::full(bb, hb * g * nc, Bl) *
            UCharArray::full(oa, NTv, O0) * UCharArray::full(ob, NTv, O0)
    Ensure exists (LA : list Z) (LB : list Z),
           outputs_related(LA, LB) &&
           UCharArray::full(wb, g@pre * nc@pre * kc@pre, X) * UIntArray::full(bb, hb * g@pre * nc@pre, Bl) *
           UCharArray::full(oa, NTv, LA) * UCharArray::full(ob, NTv, LB) */
{
  xnn_x8_packw_gemm_goi_ukernel_x8c8__avx2(g, nc, kc, nr, kr, sr, weights, bias, scale, out_a, extra_bytes, params)
    /*@ where wb = wb, X = X, hb = hb, bb = bb, Bl = Bl, ob = oa, O0 = O0, NBv = NBv, BLKv = BLKv, NTv = NTv */;
  xnn_x8_packw_gemm_goi_ukernel_x8c8__rvv(g, nc, kc, nr, kr, sr, weights, bias, scale, out_b, extra_bytes, params) /*@ where wb = wb, X = X, hb = hb, bb = bb, Bl = Bl, ob = ob, O0 = O0, NBv = NBv, BLKv = BLKv, NTv = NTv, vf = vf */;
}
