#include "../model.h"

int8_t qcp_lane8(int8x8_t w, int k)
/*@ Require 0 <= k && k < 8 && emp
    Ensure __return == lane8(w, k) && -128 <= __return && __return <= 127 && emp */;

int8_t qcp_max_s8(int8_t x, int8_t y)
/*@ Require -128 <= x && x <= 127 && -128 <= y && y <= 127 && emp
    Ensure __return == zmax(x, y) && emp */;

int8x8_t qcp_pack8(int8_t m0, int8_t m1, int8_t m2, int8_t m3, int8_t m4, int8_t m5, int8_t m6, int8_t m7)
/*@ Require -128 <= m0 && m0 <= 127 && -128 <= m1 && m1 <= 127 && -128 <= m2 && m2 <= 127 && -128 <= m3 && m3 <= 127 && -128 <= m4 && m4 <= 127 && -128 <= m5 && m5 <= 127 && -128 <= m6 && m6 <= 127 && -128 <= m7 && m7 <= 127 && emp
    Ensure __return == pack8(m0, m1, m2, m3, m4, m5, m6, m7) && emp */;

/* vpmax_s8(a,b): pairwise signed max; lane i (0..3) = max(a[2i],a[2i+1]), lane 4+i = max(b[2i],b[2i+1]) */
int8x8_t vpmax_s8(int8x8_t a, int8x8_t b)
/*@ Require emp
    Ensure __return == pack8(zmax(lane8(a, 0), lane8(a, 1)), zmax(lane8(a, 2), lane8(a, 3)), zmax(lane8(a, 4), lane8(a, 5)), zmax(lane8(a, 6), lane8(a, 7)), zmax(lane8(b, 0), lane8(b, 1)), zmax(lane8(b, 2), lane8(b, 3)), zmax(lane8(b, 4), lane8(b, 5)), zmax(lane8(b, 6), lane8(b, 7))) && emp */
{
  int8_t a0 = qcp_lane8(a, 0);
  int8_t a1 = qcp_lane8(a, 1);
  int8_t a2 = qcp_lane8(a, 2);
  int8_t a3 = qcp_lane8(a, 3);
  int8_t a4 = qcp_lane8(a, 4);
  int8_t a5 = qcp_lane8(a, 5);
  int8_t a6 = qcp_lane8(a, 6);
  int8_t a7 = qcp_lane8(a, 7);
  int8_t b0 = qcp_lane8(b, 0);
  int8_t b1 = qcp_lane8(b, 1);
  int8_t b2 = qcp_lane8(b, 2);
  int8_t b3 = qcp_lane8(b, 3);
  int8_t b4 = qcp_lane8(b, 4);
  int8_t b5 = qcp_lane8(b, 5);
  int8_t b6 = qcp_lane8(b, 6);
  int8_t b7 = qcp_lane8(b, 7);
  int8_t p0 = qcp_max_s8(a0, a1);
  int8_t p1 = qcp_max_s8(a2, a3);
  int8_t p2 = qcp_max_s8(a4, a5);
  int8_t p3 = qcp_max_s8(a6, a7);
  int8_t p4 = qcp_max_s8(b0, b1);
  int8_t p5 = qcp_max_s8(b2, b3);
  int8_t p6 = qcp_max_s8(b4, b5);
  int8_t p7 = qcp_max_s8(b6, b7);
  return qcp_pack8(p0, p1, p2, p3, p4, p5, p6, p7);
}
