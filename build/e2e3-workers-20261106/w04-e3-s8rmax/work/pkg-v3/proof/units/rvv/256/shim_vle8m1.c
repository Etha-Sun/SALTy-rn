#include "frontend.h"

void qcp_p_vle8_v_i8m1(vint8m1_t *qcp_r, const signed char *qcp_a0, size_t qcp_a1)
/*@ With (x : Z)
    Require qcp_a1 == 1 && store(qcp_a0, char, x) * CharArray::undef_full(qcp_r->s, 32)
    Ensure exists T, Zlength(T) == 32 - 1 &&
           store(qcp_a0@pre, char, x) * CharArray::full(qcp_r@pre->s, 32, cons(x, T)) */
{
  size_t i;
  signed char v = *qcp_a0;
  /*@ Inv 0 <= i && i <= 32 && v == x &&
          store(qcp_a0@pre, char, x) *
          CharArray::full(qcp_r@pre->s, i, repeat_Z(x, i)) *
          CharArray::undef_seg(qcp_r@pre->s, i, 32) */
  for (i = 0; i < 32; ++i) {
    qcp_r->s[i] = v;
  }
}
