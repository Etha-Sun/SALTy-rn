#include "frontend.h"

void qcp_p_vle8_v_i8m8(vint8m8_t *qcp_r, const int8_t *qcp_a0, size_t qcp_a1)
/*@ With (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= n && qcp_a1 <= 512 &&
            CharArray::full(qcp_a0, n, L) * CharArray::undef_full(qcp_r->s, 512)
    Ensure exists T, Zlength(T) == 512 - qcp_a1@pre &&
           CharArray::full(qcp_a0@pre, n, L) *
           CharArray::full(qcp_r@pre->s, 512, app(sublist(0, qcp_a1@pre, L), T)) */
{
  size_t i;
  /*@ Inv 0 <= i && i <= qcp_a1@pre &&
          CharArray::full(qcp_a0@pre, n, L) *
          CharArray::full(qcp_r@pre->s, i, sublist(0, i, L)) *
          CharArray::undef_seg(qcp_r@pre->s, i, 512) */
  for (i = 0; i < qcp_a1; ++i) {
    qcp_r->s[i] = qcp_a0[i];
  }
  /*@ Inv qcp_a1@pre <= i && i <= 512 &&
          CharArray::full(qcp_a0@pre, n, L) *
          CharArray::full(qcp_r@pre->s, i, app(sublist(0, qcp_a1@pre, L), repeat_Z(0, i - qcp_a1@pre))) *
          CharArray::undef_seg(qcp_r@pre->s, i, 512) */
  for (; i < 512; ++i) {
    qcp_r->s[i] = 0;
  }
}
