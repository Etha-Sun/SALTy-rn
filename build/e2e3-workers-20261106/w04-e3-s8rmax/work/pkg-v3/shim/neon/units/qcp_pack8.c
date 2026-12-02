#include "../model.h"

/* pack 8 int8 lanes into one uint64 register (helper) */
int8x8_t qcp_pack8(int8_t m0, int8_t m1, int8_t m2, int8_t m3, int8_t m4, int8_t m5, int8_t m6, int8_t m7)
/*@ Require -128 <= m0 && m0 <= 127 && -128 <= m1 && m1 <= 127 && -128 <= m2 && m2 <= 127 && -128 <= m3 && m3 <= 127 && -128 <= m4 && m4 <= 127 && -128 <= m5 && m5 <= 127 && -128 <= m6 && m6 <= 127 && -128 <= m7 && m7 <= 127 && emp
    Ensure __return == pack8(m0, m1, m2, m3, m4, m5, m6, m7) && emp */
{
  int8x8_t r = (int8x8_t)(uint8_t)m7;
  r = r * 256 + (uint8_t)m6;
  r = r * 256 + (uint8_t)m5;
  r = r * 256 + (uint8_t)m4;
  r = r * 256 + (uint8_t)m3;
  r = r * 256 + (uint8_t)m2;
  r = r * 256 + (uint8_t)m1;
  r = r * 256 + (uint8_t)m0;
  return r;
}
