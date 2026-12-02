#include "../model.h"

int8x8_t qcp_pack8(int8_t m0, int8_t m1, int8_t m2, int8_t m3, int8_t m4, int8_t m5, int8_t m6, int8_t m7)
/*@ Require -128 <= m0 && m0 <= 127 && -128 <= m1 && m1 <= 127 && -128 <= m2 && m2 <= 127 && -128 <= m3 && m3 <= 127 && -128 <= m4 && m4 <= 127 && -128 <= m5 && m5 <= 127 && -128 <= m6 && m6 <= 127 && -128 <= m7 && m7 <= 127 && emp
    Ensure __return == pack8(m0, m1, m2, m3, m4, m5, m6, m7) && emp */;

/* vget_high_s8(a): lanes 8..15 of a (called through a frontend macro taking &a) */
int8x8_t qcp_vget_high_s8(const int8x16_t *a)
/*@ With (a0:Z) (a1:Z) (a2:Z) (a3:Z) (a4:Z) (a5:Z) (a6:Z) (a7:Z) (a8:Z) (a9:Z) (a10:Z) (a11:Z) (a12:Z) (a13:Z) (a14:Z) (a15:Z)
    Require store(&(a->s0),char,a0) * store(&(a->s1),char,a1) * store(&(a->s2),char,a2) * store(&(a->s3),char,a3) * store(&(a->s4),char,a4) * store(&(a->s5),char,a5) * store(&(a->s6),char,a6) * store(&(a->s7),char,a7) * store(&(a->s8),char,a8) * store(&(a->s9),char,a9) * store(&(a->s10),char,a10) * store(&(a->s11),char,a11) * store(&(a->s12),char,a12) * store(&(a->s13),char,a13) * store(&(a->s14),char,a14) * store(&(a->s15),char,a15)
    Ensure __return == pack8(a8, a9, a10, a11, a12, a13, a14, a15) && store(&(a->s0),char,a0) * store(&(a->s1),char,a1) * store(&(a->s2),char,a2) * store(&(a->s3),char,a3) * store(&(a->s4),char,a4) * store(&(a->s5),char,a5) * store(&(a->s6),char,a6) * store(&(a->s7),char,a7) * store(&(a->s8),char,a8) * store(&(a->s9),char,a9) * store(&(a->s10),char,a10) * store(&(a->s11),char,a11) * store(&(a->s12),char,a12) * store(&(a->s13),char,a13) * store(&(a->s14),char,a14) * store(&(a->s15),char,a15) */
{
  return qcp_pack8(a->s8, a->s9, a->s10, a->s11, a->s12, a->s13, a->s14, a->s15);
}
