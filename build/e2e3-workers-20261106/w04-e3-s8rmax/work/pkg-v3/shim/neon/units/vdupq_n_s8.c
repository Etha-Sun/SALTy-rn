#include "../model.h"

/* vdupq_n_s8(v): all 16 lanes = v */
int8x16_t vdupq_n_s8(int8_t v)
/*@ Require -128 <= v && v <= 127 && emp
    Ensure store(&(__return.s0),char,v) * store(&(__return.s1),char,v) * store(&(__return.s2),char,v) * store(&(__return.s3),char,v) * store(&(__return.s4),char,v) * store(&(__return.s5),char,v) * store(&(__return.s6),char,v) * store(&(__return.s7),char,v) * store(&(__return.s8),char,v) * store(&(__return.s9),char,v) * store(&(__return.s10),char,v) * store(&(__return.s11),char,v) * store(&(__return.s12),char,v) * store(&(__return.s13),char,v) * store(&(__return.s14),char,v) * store(&(__return.s15),char,v) */
{
  int8x16_t r;
  r.s0 = v;
  r.s1 = v;
  r.s2 = v;
  r.s3 = v;
  r.s4 = v;
  r.s5 = v;
  r.s6 = v;
  r.s7 = v;
  r.s8 = v;
  r.s9 = v;
  r.s10 = v;
  r.s11 = v;
  r.s12 = v;
  r.s13 = v;
  r.s14 = v;
  r.s15 = v;
  return r;
}
