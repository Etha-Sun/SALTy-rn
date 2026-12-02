/* Shared x86 (SSE/AVX) intrinsic contracts, out-parameter form (rule tool X-C): a vector is a struct with one
   unsigned-int array field s (8 lanes for __m256/__m256i, 4 for __m128/__m128i); the result is written through
   qcp_r; every contract is functional: result lanes = a named Coq list function of contracts/x86/AvxLists.v applied
   to the operand lanes (no False, no existential).  No function bodies: faithfulness is evidenced by the
   differential tests (difftest/), not proved. */
void qcpo__mm256_loadu_ps(__m256 *qcp_r, const float *a0)
/*@ With (base : Z) (n : Z) (idx : Z) (L : list fp32)
    Require 0 <= idx && idx + 8 <= n && a0 == base + idx * sizeof(float) &&
            FloatArray::full(base, n, L) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure FloatArray::full(base, n, L) * UIntArray::full(qcp_r@pre->s, 8, avx_loadu_ps_list(L, idx)) */;
void qcpo__mm256_set1_ps(__m256 *qcp_r, float a0)
/*@ Require UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(qcp_r@pre->s, 8, avx_set1_list(a0@pre)) */;
void qcpo__mm256_max_ps(__m256 *qcp_r, const __m256 *a0, const __m256 *a1)
/*@ With (X : list Z) (Y : list Z)
    Require UIntArray::full(a0->s, 8, X) * UIntArray::full(a1->s, 8, Y) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(a0@pre->s, 8, X) * UIntArray::full(a1@pre->s, 8, Y) *
           UIntArray::full(qcp_r@pre->s, 8, avx_max256_list(X, Y)) */;
void qcpo__mm256_castps256_ps128(__m128 *qcp_r, const __m256 *a0)
/*@ With (X : list Z)
    Require UIntArray::full(a0->s, 8, X) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure UIntArray::full(a0@pre->s, 8, X) * UIntArray::full(qcp_r@pre->s, 4, avx_cast256_128_list(X)) */;
void qcpo__mm256_extractf128_ps(__m128 *qcp_r, const __m256 *a0, int a1)
/*@ With (X : list Z)
    Require a1 == 1 && UIntArray::full(a0->s, 8, X) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure UIntArray::full(a0@pre->s, 8, X) * UIntArray::full(qcp_r@pre->s, 4, avx_extractf128_hi_list(X)) */;
void qcpo__mm_max_ps(__m128 *qcp_r, const __m128 *a0, const __m128 *a1)
/*@ With (X : list Z) (Y : list Z)
    Require UIntArray::full(a0->s, 4, X) * UIntArray::full(a1->s, 4, Y) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure UIntArray::full(a0@pre->s, 4, X) * UIntArray::full(a1@pre->s, 4, Y) *
           UIntArray::full(qcp_r@pre->s, 4, avx_max128_list(X, Y)) */;
void qcpo__mm_max_ss(__m128 *qcp_r, const __m128 *a0, const __m128 *a1)
/*@ With (X : list Z) (Y : list Z)
    Require UIntArray::full(a0->s, 4, X) * UIntArray::full(a1->s, 4, Y) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure UIntArray::full(a0@pre->s, 4, X) * UIntArray::full(a1@pre->s, 4, Y) *
           UIntArray::full(qcp_r@pre->s, 4, avx_max_ss_list(X, Y)) */;
void qcpo__mm_movehl_ps(__m128 *qcp_r, const __m128 *a0, const __m128 *a1)
/*@ With (X : list Z) (Y : list Z)
    Require UIntArray::full(a0->s, 4, X) * UIntArray::full(a1->s, 4, Y) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure UIntArray::full(a0@pre->s, 4, X) * UIntArray::full(a1@pre->s, 4, Y) *
           UIntArray::full(qcp_r@pre->s, 4, avx_movehl_list(X, Y)) */;
void qcpo__mm_movehdup_ps(__m128 *qcp_r, const __m128 *a0)
/*@ With (X : list Z)
    Require UIntArray::full(a0->s, 4, X) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure UIntArray::full(a0@pre->s, 4, X) * UIntArray::full(qcp_r@pre->s, 4, avx_movehdup_list(X)) */;
float qcpo__mm_cvtss_f32(const __m128 *a0)
/*@ With (X : list Z)
    Require UIntArray::full(a0->s, 4, X)
    Ensure bits32(__return) == avx_cvtss_bits(X) && UIntArray::full(a0@pre->s, 4, X) */;
void qcp_copy___m128(__m128 *dst, const __m128 *src)
/*@ With (V : list Z)
    Require UIntArray::undef_full(dst->s, 4) * UIntArray::full(src->s, 4, V)
    Ensure UIntArray::full(src@pre->s, 4, V) * UIntArray::full(dst@pre->s, 4, V) */;
void qcp_copy___m256(__m256 *dst, const __m256 *src)
/*@ With (V : list Z)
    Require UIntArray::undef_full(dst->s, 8) * UIntArray::full(src->s, 8, V)
    Ensure UIntArray::full(src@pre->s, 8, V) * UIntArray::full(dst@pre->s, 8, V) */;
