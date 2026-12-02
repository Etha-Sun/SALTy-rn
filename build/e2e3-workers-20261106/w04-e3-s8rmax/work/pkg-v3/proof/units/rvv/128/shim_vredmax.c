#include "frontend.h"

void qcp_p_vredmax(vint8m1_t *qcp_r, const vint8m8_t *qcp_a0, const vint8m1_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z) (B : list Z)
    Require 0 < qcp_a2 && qcp_a2 <= 128 &&
            CharArray::undef_full(qcp_r->s, 16) * CharArray::full(qcp_a0->s, 128, V) * CharArray::full(qcp_a1->s, 16, B)
    Ensure exists T, Zlength(T) == 16 - 1 &&
           CharArray::full(qcp_a0@pre->s, 128, V) * CharArray::full(qcp_a1@pre->s, 16, B) *
           CharArray::full(qcp_r@pre->s, 16, cons(rmax_fold(Znth(0, B, 0), sublist(0, qcp_a2@pre, V)), T)) */
{
  size_t i;
  signed char acc = qcp_a1->s[0];
  /*@ Inv 0 <= i && i <= qcp_a2@pre && acc == rmax_fold(Znth(0, B, 0), sublist(0, i, V)) &&
          CharArray::undef_full(qcp_r@pre->s, 16) *
          CharArray::full(qcp_a0@pre->s, 128, V) * CharArray::full(qcp_a1@pre->s, 16, B) */
  for (i = 0; i < qcp_a2; ++i) {
    signed char x = qcp_a0->s[i];
    if (x > acc) {
      acc = x;
    }
  }
  /*@ Inv 0 <= i && i <= 16 && acc == rmax_fold(Znth(0, B, 0), sublist(0, qcp_a2@pre, V)) &&
          CharArray::full(qcp_a0@pre->s, 128, V) * CharArray::full(qcp_a1@pre->s, 16, B) *
          CharArray::full(qcp_r@pre->s, i, repeat_Z(acc, i)) *
          CharArray::undef_seg(qcp_r@pre->s, i, 16) */
  for (i = 0; i < 16; ++i) {
    qcp_r->s[i] = acc;
  }
}
