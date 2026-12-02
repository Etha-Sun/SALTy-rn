#include "../model.h"

int8_t qcp_read_s8(const int8_t *p, long long i)
/*@ With (base:Z) (count:Z) (idx:Z) (L:list Z)
    Require 0 <= idx && 0 <= i && idx + i < count && p == base + idx && CharArray::full(base, count, L)
    Ensure __return == L[idx + i] && CharArray::full(base, count, L) */;

/* vld1q_s8(p): lane i = p[i], i = 0..15 (16 bytes, no alignment requirement) */
int8x16_t vld1q_s8(const int8_t *p)
/*@ With (base:Z) (count:Z) (idx:Z) (L:list Z)
    Require 0 <= idx && idx + 16 <= count && p == base + idx && CharArray::full(base, count, L)
    Ensure CharArray::full(base, count, L) * store(&(__return.s0),char,L[idx + 0]) * store(&(__return.s1),char,L[idx + 1]) * store(&(__return.s2),char,L[idx + 2]) * store(&(__return.s3),char,L[idx + 3]) * store(&(__return.s4),char,L[idx + 4]) * store(&(__return.s5),char,L[idx + 5]) * store(&(__return.s6),char,L[idx + 6]) * store(&(__return.s7),char,L[idx + 7]) * store(&(__return.s8),char,L[idx + 8]) * store(&(__return.s9),char,L[idx + 9]) * store(&(__return.s10),char,L[idx + 10]) * store(&(__return.s11),char,L[idx + 11]) * store(&(__return.s12),char,L[idx + 12]) * store(&(__return.s13),char,L[idx + 13]) * store(&(__return.s14),char,L[idx + 14]) * store(&(__return.s15),char,L[idx + 15]) */
{
  int8x16_t r;
  r.s0 = qcp_read_s8(p, 0) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s1 = qcp_read_s8(p, 1) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s2 = qcp_read_s8(p, 2) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s3 = qcp_read_s8(p, 3) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s4 = qcp_read_s8(p, 4) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s5 = qcp_read_s8(p, 5) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s6 = qcp_read_s8(p, 6) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s7 = qcp_read_s8(p, 7) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s8 = qcp_read_s8(p, 8) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s9 = qcp_read_s8(p, 9) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s10 = qcp_read_s8(p, 10) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s11 = qcp_read_s8(p, 11) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s12 = qcp_read_s8(p, 12) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s13 = qcp_read_s8(p, 13) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s14 = qcp_read_s8(p, 14) /*@ where base=base,count=count,idx=idx,L=L */;
  r.s15 = qcp_read_s8(p, 15) /*@ where base=base,count=count,idx=idx,L=L */;
  return r;
}
