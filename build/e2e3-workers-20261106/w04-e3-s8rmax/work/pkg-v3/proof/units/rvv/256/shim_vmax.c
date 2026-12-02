#include "frontend.h"

void qcp_p_vmax_vv_i8m8_tu(vint8m8_t *qcp_r, const vint8m8_t *qcp_a0, const vint8m8_t *qcp_a1, const vint8m8_t *qcp_a2, size_t qcp_a3)
/*@ With (M : list Z) (Y : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a3 && qcp_a3 <= 256 &&
            CharArray::undef_full(qcp_r->s, 256) * CharArray::full(qcp_a1->s, 256, M) * CharArray::full(qcp_a2->s, 256, Y)
    Ensure CharArray::full(qcp_a1@pre->s, 256, M) * CharArray::full(qcp_a2@pre->s, 256, Y) *
           CharArray::full(qcp_r@pre->s, 256, vmax_tu_list(qcp_a3@pre, M, Y)) */
{
  size_t i;
  /*@ Inv 0 <= i && i <= 256 &&
          CharArray::full(qcp_a1@pre->s, 256, M) * CharArray::full(qcp_a2@pre->s, 256, Y) *
          CharArray::full(qcp_r@pre->s, i, sublist(0, i, vmax_tu_list(qcp_a3@pre, M, Y))) *
          CharArray::undef_seg(qcp_r@pre->s, i, 256) */
  for (i = 0; i < 256; ++i) {
    signed char x = qcp_a1->s[i];
    if (i < qcp_a3) {
      signed char y = qcp_a2->s[i];
      if (y > x) {
        x = y;
      }
    }
    qcp_r->s[i] = x;
  }
}
