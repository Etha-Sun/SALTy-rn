/* Optional sparse vsse32 specs. Include after the base header. */
/*@ Import Coq Require Import VektoRvv.RvvArray */
/*@ Extern Coq (rv_sparse_undef : Z -> Z -> Z -> Assertion)
               (rv_sparse_full : Z -> Z -> Z -> list Z -> Assertion)
               (rv_sparse_disjoint : Z -> Z -> Prop) */
void qcp_p_vsse32_v_u32m2(uint32_t *qcp_a0, long long qcp_a1, const vuint32m2_t *qcp_a2, size_t qcp_a3)
/*@ sparse With (A : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 16 && rv_sparse_disjoint(qcp_a3, qcp_a1) &&
      rv_sparse_undef((size_t)qcp_a0, qcp_a1, qcp_a3) * UIntArray::full(qcp_a2->s, 16, A)
    Ensure rv_sparse_full((size_t)qcp_a0@pre, qcp_a1@pre, qcp_a3@pre, rv_vse_u32_list(qcp_a3@pre, A)) *
      UIntArray::full(qcp_a2@pre->s, 16, A) */;

void qcp_p_vsse32_v_u32m2_ustride(uint32_t *qcp_a0, size_t qcp_a1, const vuint32m2_t *qcp_a2, size_t qcp_a3)
/*@ sparse With (A : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 16 && rv_sparse_disjoint(qcp_a3, rv_decode_ustride(qcp_a1)) &&
      rv_sparse_undef((size_t)qcp_a0, rv_decode_ustride(qcp_a1), qcp_a3) * UIntArray::full(qcp_a2->s, 16, A)
    Ensure rv_sparse_full((size_t)qcp_a0@pre, rv_decode_ustride(qcp_a1@pre), qcp_a3@pre, rv_vse_u32_list(qcp_a3@pre, A)) *
      UIntArray::full(qcp_a2@pre->s, 16, A) */;

void qcp_p_vsse32_v_u32m2(uint32_t *qcp_a0, long long qcp_a1, const vuint32m2_t *qcp_a2, size_t qcp_a3)
/*@ window With (b : Z) (n : Z) (L : list Z) (A : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 16 && b <= (size_t)qcp_a0 && (size_t)qcp_a0 + rv_stride_width(1, qcp_a3) <= b+4*n && b <= (size_t)qcp_a0 + rv_stride_last(qcp_a3, qcp_a1) && (size_t)qcp_a0 + rv_stride_last(qcp_a3, qcp_a1) + rv_stride_width(1, qcp_a3) <= b+4*n &&
      UIntArray::full(b, n, L) * UIntArray::full(qcp_a2->s, 16, A)
    Ensure exists T, rv_vsse32_ok(qcp_a3@pre, (size_t)qcp_a0@pre-b, qcp_a1@pre, A, L, T) &&
      UIntArray::full(b, n, T) * UIntArray::full(qcp_a2@pre->s, 16, A) */;

void qcp_p_vsse32_v_u32m2_ustride(uint32_t *qcp_a0, size_t qcp_a1, const vuint32m2_t *qcp_a2, size_t qcp_a3)
/*@ window With (b : Z) (n : Z) (L : list Z) (A : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 16 && b <= (size_t)qcp_a0 && (size_t)qcp_a0 + rv_stride_width(1, qcp_a3) <= b+4*n && b <= (size_t)qcp_a0 + rv_stride_last(qcp_a3, rv_decode_ustride(qcp_a1)) && (size_t)qcp_a0 + rv_stride_last(qcp_a3, rv_decode_ustride(qcp_a1)) + rv_stride_width(1, qcp_a3) <= b+4*n &&
      UIntArray::full(b, n, L) * UIntArray::full(qcp_a2->s, 16, A)
    Ensure exists T, rv_uvsse32_ok(qcp_a3@pre, (size_t)qcp_a0@pre-b, qcp_a1@pre, A, L, T) &&
      UIntArray::full(b, n, T) * UIntArray::full(qcp_a2@pre->s, 16, A) */;
