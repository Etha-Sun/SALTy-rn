void qcpo__mm256_sub_epi32(__m256i *qcp_r, const __m256i *a0, const __m256i *a1)
/*@ With (X0 : list Z) (X1 : list Z)
    Require UIntArray::full(a0->s, 8, X0) * UIntArray::full(a1->s, 8, X1) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(a0@pre->s, 8, X0) * UIntArray::full(a1@pre->s, 8, X1) * UIntArray::full(qcp_r@pre->s, 8, x86_sub_epi32_list(X0, X1)) */;
void qcpo__mm256_mullo_epi32(__m256i *qcp_r, const __m256i *a0, const __m256i *a1)
/*@ With (X0 : list Z) (X1 : list Z)
    Require UIntArray::full(a0->s, 8, X0) * UIntArray::full(a1->s, 8, X1) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(a0@pre->s, 8, X0) * UIntArray::full(a1@pre->s, 8, X1) * UIntArray::full(qcp_r@pre->s, 8, x86_mullo_epi32_list(X0, X1)) */;
void qcpo__mm256_cmpgt_epi32(__m256i *qcp_r, const __m256i *a0, const __m256i *a1)
/*@ With (X0 : list Z) (X1 : list Z)
    Require UIntArray::full(a0->s, 8, X0) * UIntArray::full(a1->s, 8, X1) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(a0@pre->s, 8, X0) * UIntArray::full(a1@pre->s, 8, X1) * UIntArray::full(qcp_r@pre->s, 8, x86_cmpgt_epi32_list(X0, X1)) */;
void qcpo__mm256_mul_ps(__m256 *qcp_r, const __m256 *a0, const __m256 *a1)
/*@ With (X0 : list Z) (X1 : list Z)
    Require UIntArray::full(a0->s, 8, X0) * UIntArray::full(a1->s, 8, X1) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(a0@pre->s, 8, X0) * UIntArray::full(a1@pre->s, 8, X1) * UIntArray::full(qcp_r@pre->s, 8, x86_mul_ps_list(X0, X1)) */;
void qcpo__mm256_add_ps(__m256 *qcp_r, const __m256 *a0, const __m256 *a1)
/*@ With (X0 : list Z) (X1 : list Z)
    Require UIntArray::full(a0->s, 8, X0) * UIntArray::full(a1->s, 8, X1) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(a0@pre->s, 8, X0) * UIntArray::full(a1@pre->s, 8, X1) * UIntArray::full(qcp_r@pre->s, 8, x86_add_ps_list(X0, X1)) */;
void qcpo__mm256_min_ps(__m256 *qcp_r, const __m256 *a0, const __m256 *a1)
/*@ With (X0 : list Z) (X1 : list Z)
    Require UIntArray::full(a0->s, 8, X0) * UIntArray::full(a1->s, 8, X1) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(a0@pre->s, 8, X0) * UIntArray::full(a1@pre->s, 8, X1) * UIntArray::full(qcp_r@pre->s, 8, x86_min_ps_list(X0, X1)) */;
void qcpo__mm256_max_ps(__m256 *qcp_r, const __m256 *a0, const __m256 *a1)
/*@ With (X0 : list Z) (X1 : list Z)
    Require UIntArray::full(a0->s, 8, X0) * UIntArray::full(a1->s, 8, X1) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(a0@pre->s, 8, X0) * UIntArray::full(a1@pre->s, 8, X1) * UIntArray::full(qcp_r@pre->s, 8, x86_max_ps_list(X0, X1)) */;
void qcpo__mm256_blendv_epi8(__m256i *qcp_r, const __m256i *a0, const __m256i *a1, const __m256i *a2)
/*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z)
    Require UIntArray::full(a0->s, 8, X0) * UIntArray::full(a1->s, 8, X1) * UIntArray::full(a2->s, 8, X2) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(a0@pre->s, 8, X0) * UIntArray::full(a1@pre->s, 8, X1) * UIntArray::full(a2@pre->s, 8, X2) * UIntArray::full(qcp_r@pre->s, 8, x86_blendv_epi8_list(X0, X1, X2)) */;
void qcpo__mm256_blendv_ps(__m256 *qcp_r, const __m256 *a0, const __m256 *a1, const __m256 *a2)
/*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z)
    Require UIntArray::full(a0->s, 8, X0) * UIntArray::full(a1->s, 8, X1) * UIntArray::full(a2->s, 8, X2) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(a0@pre->s, 8, X0) * UIntArray::full(a1@pre->s, 8, X1) * UIntArray::full(a2@pre->s, 8, X2) * UIntArray::full(qcp_r@pre->s, 8, x86_blendv_ps_list(X0, X1, X2)) */;
void qcpo__mm256_cvtepi32_ps(__m256 *qcp_r, const __m256i *a0)
/*@ With (X0 : list Z)
    Require UIntArray::full(a0->s, 8, X0) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(a0@pre->s, 8, X0) * UIntArray::full(qcp_r@pre->s, 8, x86_cvtepi32_ps_list(X0)) */;
void qcpo__mm256_castsi256_ps(__m256 *qcp_r, const __m256i *a0)
/*@ With (X0 : list Z)
    Require UIntArray::full(a0->s, 8, X0) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(a0@pre->s, 8, X0) * UIntArray::full(qcp_r@pre->s, 8, x86_cast256_list(X0)) */;
void qcpo__mm256_castps_si256(__m256i *qcp_r, const __m256 *a0)
/*@ With (X0 : list Z)
    Require UIntArray::full(a0->s, 8, X0) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(a0@pre->s, 8, X0) * UIntArray::full(qcp_r@pre->s, 8, x86_cast256_list(X0)) */;
void qcpo__mm256_setzero_si256(__m256i *qcp_r)
/*@ Require UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(qcp_r@pre->s, 8, x86_setzero_list) */;
void qcpo__mm256_set1_epi32(__m256i *qcp_r, int a0)
/*@ Require UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(qcp_r@pre->s, 8, x86_set1_epi32_list(a0@pre)) */;
void qcpo__mm256_set1_ps(__m256 *qcp_r, float a0)
/*@ Require UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(qcp_r@pre->s, 8, x86_set1_ps_list(a0@pre)) */;
void qcpo__mm256_castsi256_si128(__m128i *qcp_r, const __m256i *a0)
/*@ With (X0 : list Z)
    Require UIntArray::full(a0->s, 8, X0) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure UIntArray::full(a0@pre->s, 8, X0) * UIntArray::full(qcp_r@pre->s, 4, x86_castsi256_si128_list(X0)) */;
void qcpo__mm256_extracti128_si256(__m128i *qcp_r, const __m256i *a0, int a1)
/*@ With (X0 : list Z)
    Require 0 <= a1 && a1 <= 1 && UIntArray::full(a0->s, 8, X0) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure UIntArray::full(a0@pre->s, 8, X0) * UIntArray::full(qcp_r@pre->s, 4, x86_extracti128_list(X0, a1@pre)) */;
void qcpo__mm256_cvtepi8_epi32(__m256i *qcp_r, const __m128i *a0)
/*@ With (X0 : list Z)
    Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 8)
    Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 8, x86_cvtepi8_epi32_list(X0)) */;
void qcpo__mm_packs_epi32(__m128i *qcp_r, const __m128i *a0, const __m128i *a1)
/*@ With (X0 : list Z) (X1 : list Z)
    Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, x86_packs_epi32_list(X0, X1)) */;
void qcpo__mm_packs_epi16(__m128i *qcp_r, const __m128i *a0, const __m128i *a1)
/*@ With (X0 : list Z) (X1 : list Z)
    Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, x86_packs_epi16_list(X0, X1)) */;
void qcpo__mm_srli_epi64(__m128i *qcp_r, const __m128i *a0, int a1)
/*@ With (X0 : list Z)
    Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, x86_srli_epi64_list(X0, a1@pre)) */;
void qcpo__mm_srli_epi32(__m128i *qcp_r, const __m128i *a0, int a1)
/*@ With (X0 : list Z)
    Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, x86_srli_epi32_list(X0, a1@pre)) */;
void qcpo__mm_loadu_si64(__m128i *qcp_r, const void *a0)
/*@ With (A : list Z)
    Require Zlength(A) == 8 && CharArray::full(a0, 8, A) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure CharArray::full(a0@pre, 8, A) * UIntArray::full(qcp_r@pre->s, 4, x86_loadu_si64_list(A)) */;
void qcpo__mm_loadu_si128(__m128i *qcp_r, const void *a0)
/*@ With (A : list Z)
    Require Zlength(A) == 16 && CharArray::full(a0, 16, A) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure CharArray::full(a0@pre, 16, A) * UIntArray::full(qcp_r@pre->s, 4, x86_loadu_si128_list(A)) */;
void qcpo__mm_storeu_si64(void *a0, const __m128i *a1)
/*@ With (W : list Z) (V : list Z)
    Require Zlength(W) == 8 && CharArray::full(a0, 8, W) * UIntArray::full(a1->s, 4, V)
    Ensure CharArray::full(a0@pre, 8, x86_storeu_si64_list(V)) * UIntArray::full(a1@pre->s, 4, V) */;
void qcpo__mm_storeu_si32(void *a0, const __m128i *a1)
/*@ With (W : list Z) (V : list Z)
    Require Zlength(W) == 4 && CharArray::full(a0, 4, W) * UIntArray::full(a1->s, 4, V)
    Ensure CharArray::full(a0@pre, 4, x86_storeu_si32_list(V)) * UIntArray::full(a1@pre->s, 4, V) */;
void qcpo__mm_storeu_si16(void *a0, const __m128i *a1)
/*@ With (W : list Z) (V : list Z)
    Require Zlength(W) == 2 && CharArray::full(a0, 2, W) * UIntArray::full(a1->s, 4, V)
    Ensure CharArray::full(a0@pre, 2, x86_storeu_si16_list(V)) * UIntArray::full(a1@pre->s, 4, V) */;
int qcpo__mm_extract_epi8(const __m128i *a0, int a1)
/*@ With (V : list Z)
    Require 0 <= a1 && a1 < 16 && UIntArray::full(a0->s, 4, V)
    Ensure __return == x86_extract_epi8_val(V, a1@pre) && UIntArray::full(a0@pre->s, 4, V) */;
void qcp_copy___m128i(__m128i *dst, const __m128i *src)
/*@ With (V : list Z)
    Require UIntArray::undef_full(dst->s, 4) * UIntArray::full(src->s, 4, V)
    Ensure UIntArray::full(src@pre->s, 4, V) * UIntArray::full(dst@pre->s, 4, V) */;
void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;
