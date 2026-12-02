#include "frontend.h"

signed char qcp_p_vmv_x_s_i8m1_i8(const vint8m1_t *qcp_a0)
/*@ With (B : list Z)
    Require CharArray::full(qcp_a0->s, 32, B)
    Ensure __return == Znth(0, B, 0) && CharArray::full(qcp_a0@pre->s, 32, B) */
{
  return qcp_a0->s[0];
}
