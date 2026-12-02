void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;

void qcpo__mm_undefined_ps(__m128 *qcp_r)
/*@ Require UIntArray::undef_full(qcp_r->s, 4)
    Ensure exists U, Zlength(U) == 4 && UIntArray::full(qcp_r@pre->s, 4, U) */;

void qcpo__mm_loadl_pi(__m128 *qcp_r, const __m128 *a0, const __m64 *a1)
/*@ With (X : list Z) (n : Z) (Wl : list fp32)
    Require 2 <= n &&
            UIntArray::undef_full(qcp_r->s, 4) * UIntArray::full(a0->s, 4, X) * FloatArray::full(a1, n, Wl)
    Ensure UIntArray::full(a0@pre->s, 4, X) * FloatArray::full(a1@pre, n, Wl) *
           UIntArray::full(qcp_r@pre->s, 4, sse_loadl_lanes(X, Wl)) */;

void qcpo__mm_loadu_ps(__m128 *qcp_r, const float *a0)
/*@ With (b : Z) (m : Z) (F : list fp32)
    Require 0 <= ((size_t)a0 - b) && ((size_t)a0 - b) % 4 == 0 && ((size_t)a0 - b) / 4 + 4 <= m &&
            InFloatArray::full(b, m, F) * UIntArray::undef_full(qcp_r->s, 4)
    Ensure InFloatArray::full(b, m, F) *
           UIntArray::full(qcp_r@pre->s, 4, sse_loadu_lanes(F, ((size_t)a0@pre - b) / 4)) */;

void qcpo__mm_add_ps(__m128 *qcp_r, const __m128 *a0, const __m128 *a1)
/*@ With (X : list Z) (Y : list Z)
    Require UIntArray::undef_full(qcp_r->s, 4) * UIntArray::full(a0->s, 4, X) * UIntArray::full(a1->s, 4, Y)
    Ensure UIntArray::full(a0@pre->s, 4, X) * UIntArray::full(a1@pre->s, 4, Y) *
           UIntArray::full(qcp_r@pre->s, 4, sse_add_lanes(X, Y)) */;

void qcpo__mm_sub_ps(__m128 *qcp_r, const __m128 *a0, const __m128 *a1)
/*@ With (X : list Z) (Y : list Z)
    Require UIntArray::undef_full(qcp_r->s, 4) * UIntArray::full(a0->s, 4, X) * UIntArray::full(a1->s, 4, Y)
    Ensure UIntArray::full(a0@pre->s, 4, X) * UIntArray::full(a1@pre->s, 4, Y) *
           UIntArray::full(qcp_r@pre->s, 4, sse_sub_lanes(X, Y)) */;

void qcpo__mm_mul_ps(__m128 *qcp_r, const __m128 *a0, const __m128 *a1)
/*@ With (X : list Z) (Y : list Z)
    Require UIntArray::undef_full(qcp_r->s, 4) * UIntArray::full(a0->s, 4, X) * UIntArray::full(a1->s, 4, Y)
    Ensure UIntArray::full(a0@pre->s, 4, X) * UIntArray::full(a1@pre->s, 4, Y) *
           UIntArray::full(qcp_r@pre->s, 4, sse_mul_lanes(X, Y)) */;

void qcpo__mm_unpacklo_ps(__m128 *qcp_r, const __m128 *a0, const __m128 *a1)
/*@ With (X : list Z) (Y : list Z)
    Require UIntArray::undef_full(qcp_r->s, 4) * UIntArray::full(a0->s, 4, X) * UIntArray::full(a1->s, 4, Y)
    Ensure UIntArray::full(a0@pre->s, 4, X) * UIntArray::full(a1@pre->s, 4, Y) *
           UIntArray::full(qcp_r@pre->s, 4, sse_unpacklo_lanes(X, Y)) */;

void qcpo__mm_movelh_ps(__m128 *qcp_r, const __m128 *a0, const __m128 *a1)
/*@ With (X : list Z) (Y : list Z)
    Require UIntArray::undef_full(qcp_r->s, 4) * UIntArray::full(a0->s, 4, X) * UIntArray::full(a1->s, 4, Y)
    Ensure UIntArray::full(a0@pre->s, 4, X) * UIntArray::full(a1@pre->s, 4, Y) *
           UIntArray::full(qcp_r@pre->s, 4, sse_movelh_lanes(X, Y)) */;

void qcpo__mm_movehl_ps(__m128 *qcp_r, const __m128 *a0, const __m128 *a1)
/*@ With (X : list Z) (Y : list Z)
    Require UIntArray::undef_full(qcp_r->s, 4) * UIntArray::full(a0->s, 4, X) * UIntArray::full(a1->s, 4, Y)
    Ensure UIntArray::full(a0@pre->s, 4, X) * UIntArray::full(a1@pre->s, 4, Y) *
           UIntArray::full(qcp_r@pre->s, 4, sse_movehl_lanes(X, Y)) */;

void qcpo__mm_storeu_ps(float *a0, const __m128 *a1)
/*@ With (b : Z) (tot : Z) (L : list fp32) (V : list Z)
    Require 0 <= ((size_t)a0 - b) && ((size_t)a0 - b) % 4 == 0 && ((size_t)a0 - b) / 4 + 4 <= tot &&
            OutFloatArray::full(b, tot, L) * UIntArray::full(a1->s, 4, V)
    Ensure OutFloatArray::full(b, tot, ib_write(L, ((size_t)a0@pre - b) / 4, sse_storeu_vals(V))) *
           UIntArray::full(a1@pre->s, 4, V) */;

void qcpo__mm_storel_pi(__m64 *a0, const __m128 *a1)
/*@ With (b : Z) (tot : Z) (L : list fp32) (V : list Z)
    Require 0 <= ((size_t)a0 - b) && ((size_t)a0 - b) % 4 == 0 && ((size_t)a0 - b) / 4 + 2 <= tot &&
            OutFloatArray::full(b, tot, L) * UIntArray::full(a1->s, 4, V)
    Ensure OutFloatArray::full(b, tot, ib_write(L, ((size_t)a0@pre - b) / 4, sse_storel_vals(V))) *
           UIntArray::full(a1@pre->s, 4, V) */;

void qcpo__mm_store_ss(float *a0, const __m128 *a1)
/*@ With (b : Z) (tot : Z) (L : list fp32) (V : list Z)
    Require 0 <= ((size_t)a0 - b) && ((size_t)a0 - b) % 4 == 0 && ((size_t)a0 - b) / 4 + 1 <= tot &&
            OutFloatArray::full(b, tot, L) * UIntArray::full(a1->s, 4, V)
    Ensure OutFloatArray::full(b, tot, ib_write(L, ((size_t)a0@pre - b) / 4, sse_store_ss_vals(V))) *
           UIntArray::full(a1@pre->s, 4, V) */;

void qcp_copy___m128(__m128 *dst, const __m128 *src)
/*@ With (V : list Z)
    Require UIntArray::undef_full(dst->s, 4) * UIntArray::full(src->s, 4, V)
    Ensure UIntArray::full(src@pre->s, 4, V) * UIntArray::full(dst@pre->s, 4, V) */;
