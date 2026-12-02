/* Optional sliced segment store (v1.7.0, w37). Include AFTER the base header rvv_contracts_vlen128.h.
   rv_sliced_undef/full (RvvArray.v) own only the active slices (slice width = nf*E bytes at base + stride*i); gaps, inactive
   positions and all other memory stay in the frame. rv_sliced_join8 (RvvArray.v) joins the eight slice resources of one
   x8-packw tile into one contiguous block. */
/*@ Import Coq Require Import VektoRvv.RvvArray */
/*@ Extern Coq (rv_sliced_undef : Z -> Z -> Z -> Z -> Assertion)
               (rv_sliced_full : Z -> Z -> Z -> Z -> list Z -> Assertion)
               (rv_sliced_disjoint : Z -> Z -> Z -> Prop) */
void qcp_p_vssseg8e8_v_u8m1x8(uint8_t *qcp_a0, long long qcp_a1, const vuint8m1x8_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 16 && rv_sliced_disjoint(qcp_a3, qcp_a1, 8) &&
      rv_sliced_undef((size_t)qcp_a0, qcp_a1, qcp_a3, 8) * UCharArray::full(qcp_a2->s, 128, A)
    Ensure rv_sliced_full((size_t)qcp_a0@pre, qcp_a1@pre, qcp_a3@pre, 8, rv_vsseg_list(8, 16, qcp_a3@pre, A)) *
      UCharArray::full(qcp_a2@pre->s, 128, A) */;
