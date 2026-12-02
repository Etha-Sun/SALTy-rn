#include "frontend.h"

void qcp_p_copy_vint8m8_t(vint8m8_t *qcp_r, const vint8m8_t *qcp_a)
/*@ With (V : list Z) (W : list Z)
    Require CharArray::full(qcp_a->s, 128, V) * CharArray::full(qcp_r->s, 128, W)
    Ensure CharArray::full(qcp_a@pre->s, 128, V) * CharArray::full(qcp_r@pre->s, 128, V) */
{
  size_t i;
  /*@ Inv 0 <= i && i <= 128 &&
          CharArray::full(qcp_a@pre->s, 128, V) *
          CharArray::full(qcp_r@pre->s, 128, app(sublist(0, i, V), sublist(i, 128, W))) */
  for (i = 0; i < 128; ++i) {
    qcp_r->s[i] = qcp_a->s[i];
  }
}
