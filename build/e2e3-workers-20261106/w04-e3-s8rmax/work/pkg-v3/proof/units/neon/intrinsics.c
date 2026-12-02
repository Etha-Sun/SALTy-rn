#include "../../../shim/neon/model.h"
/* Truthful C models of the AArch64 NEON intrinsics used by s8-rmax.  int8x16_t is a struct of scalar
 * fields s0..s15 passed by value; int8x8_t is a 64-bit register (uint64, lane k = byte k, little endian).
 * Each function is proved by QCP against its contract. */

/* assert(c): the verified kernel must establish every assert condition */
void qcp_assert(int condition)
/*@ Require condition != 0 && emp
    Ensure emp */
{
}

/* scalar signed max (helper) */
int8_t qcp_max_s8(int8_t x, int8_t y)
/*@ Require -128 <= x && x <= 127 && -128 <= y && y <= 127 && emp
    Ensure __return == zmax(x, y) && emp */
{
  return x > y ? x : y;
}

/* read one byte p[i] of a CharArray window (helper) */
int8_t qcp_read_s8(const int8_t *p, long long i)
/*@ With (base:Z) (count:Z) (idx:Z) (L:list Z)
    Require 0 <= idx && 0 <= i && idx + i < count && p == base + idx && CharArray::full(base, count, L)
    Ensure __return == L[idx + i] && CharArray::full(base, count, L) */
{
  /*@ Assert p == p@pre && i == i@pre && 0 <= idx && 0 <= i && idx + i < count && p == base + idx && CharArray::missing_i(base, idx + i, 0, count, L) * store(pointer_offset(p, i, char), char, L[idx + i]) */
  int8_t value = p[i];
  /*@ Assert p == p@pre && i == i@pre && 0 <= idx && 0 <= i && idx + i < count && p == base + idx && CharArray::full(base, count, L) * store(&value, char, L[idx + i]) */
  return value;
}

/* lane k of a packed int8x8_t (helper) */
int8_t qcp_lane8(int8x8_t w, int k)
/*@ Require 0 <= k && k < 8 && emp
    Ensure __return == lane8(w, k) && -128 <= __return && __return <= 127 && emp */
{
  return (int8_t)(w >> (8 * k));
}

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

/* vmaxq_s8(a,b): lane-wise signed max */
int8x16_t vmaxq_s8(int8x16_t a, int8x16_t b)
/*@ With (a0:Z) (a1:Z) (a2:Z) (a3:Z) (a4:Z) (a5:Z) (a6:Z) (a7:Z) (a8:Z) (a9:Z) (a10:Z) (a11:Z) (a12:Z) (a13:Z) (a14:Z) (a15:Z) (b0:Z) (b1:Z) (b2:Z) (b3:Z) (b4:Z) (b5:Z) (b6:Z) (b7:Z) (b8:Z) (b9:Z) (b10:Z) (b11:Z) (b12:Z) (b13:Z) (b14:Z) (b15:Z)
    Require store(&(a.s0),char,a0) * store(&(a.s1),char,a1) * store(&(a.s2),char,a2) * store(&(a.s3),char,a3) * store(&(a.s4),char,a4) * store(&(a.s5),char,a5) * store(&(a.s6),char,a6) * store(&(a.s7),char,a7) * store(&(a.s8),char,a8) * store(&(a.s9),char,a9) * store(&(a.s10),char,a10) * store(&(a.s11),char,a11) * store(&(a.s12),char,a12) * store(&(a.s13),char,a13) * store(&(a.s14),char,a14) * store(&(a.s15),char,a15) * store(&(b.s0),char,b0) * store(&(b.s1),char,b1) * store(&(b.s2),char,b2) * store(&(b.s3),char,b3) * store(&(b.s4),char,b4) * store(&(b.s5),char,b5) * store(&(b.s6),char,b6) * store(&(b.s7),char,b7) * store(&(b.s8),char,b8) * store(&(b.s9),char,b9) * store(&(b.s10),char,b10) * store(&(b.s11),char,b11) * store(&(b.s12),char,b12) * store(&(b.s13),char,b13) * store(&(b.s14),char,b14) * store(&(b.s15),char,b15)
    Ensure store(&(__return.s0),char,zmax(a0, b0)) * store(&(__return.s1),char,zmax(a1, b1)) * store(&(__return.s2),char,zmax(a2, b2)) * store(&(__return.s3),char,zmax(a3, b3)) * store(&(__return.s4),char,zmax(a4, b4)) * store(&(__return.s5),char,zmax(a5, b5)) * store(&(__return.s6),char,zmax(a6, b6)) * store(&(__return.s7),char,zmax(a7, b7)) * store(&(__return.s8),char,zmax(a8, b8)) * store(&(__return.s9),char,zmax(a9, b9)) * store(&(__return.s10),char,zmax(a10, b10)) * store(&(__return.s11),char,zmax(a11, b11)) * store(&(__return.s12),char,zmax(a12, b12)) * store(&(__return.s13),char,zmax(a13, b13)) * store(&(__return.s14),char,zmax(a14, b14)) * store(&(__return.s15),char,zmax(a15, b15)) */
{
  int8x16_t r;
  r.s0 = qcp_max_s8(a.s0, b.s0);
  r.s1 = qcp_max_s8(a.s1, b.s1);
  r.s2 = qcp_max_s8(a.s2, b.s2);
  r.s3 = qcp_max_s8(a.s3, b.s3);
  r.s4 = qcp_max_s8(a.s4, b.s4);
  r.s5 = qcp_max_s8(a.s5, b.s5);
  r.s6 = qcp_max_s8(a.s6, b.s6);
  r.s7 = qcp_max_s8(a.s7, b.s7);
  r.s8 = qcp_max_s8(a.s8, b.s8);
  r.s9 = qcp_max_s8(a.s9, b.s9);
  r.s10 = qcp_max_s8(a.s10, b.s10);
  r.s11 = qcp_max_s8(a.s11, b.s11);
  r.s12 = qcp_max_s8(a.s12, b.s12);
  r.s13 = qcp_max_s8(a.s13, b.s13);
  r.s14 = qcp_max_s8(a.s14, b.s14);
  r.s15 = qcp_max_s8(a.s15, b.s15);
  return r;
}

/* vget_low_s8(a): lanes 0..7 of a (called through a frontend macro taking &a) */
int8x8_t qcp_vget_low_s8(const int8x16_t *a)
/*@ With (a0:Z) (a1:Z) (a2:Z) (a3:Z) (a4:Z) (a5:Z) (a6:Z) (a7:Z) (a8:Z) (a9:Z) (a10:Z) (a11:Z) (a12:Z) (a13:Z) (a14:Z) (a15:Z)
    Require store(&(a->s0),char,a0) * store(&(a->s1),char,a1) * store(&(a->s2),char,a2) * store(&(a->s3),char,a3) * store(&(a->s4),char,a4) * store(&(a->s5),char,a5) * store(&(a->s6),char,a6) * store(&(a->s7),char,a7) * store(&(a->s8),char,a8) * store(&(a->s9),char,a9) * store(&(a->s10),char,a10) * store(&(a->s11),char,a11) * store(&(a->s12),char,a12) * store(&(a->s13),char,a13) * store(&(a->s14),char,a14) * store(&(a->s15),char,a15)
    Ensure __return == pack8(a0, a1, a2, a3, a4, a5, a6, a7) && store(&(a->s0),char,a0) * store(&(a->s1),char,a1) * store(&(a->s2),char,a2) * store(&(a->s3),char,a3) * store(&(a->s4),char,a4) * store(&(a->s5),char,a5) * store(&(a->s6),char,a6) * store(&(a->s7),char,a7) * store(&(a->s8),char,a8) * store(&(a->s9),char,a9) * store(&(a->s10),char,a10) * store(&(a->s11),char,a11) * store(&(a->s12),char,a12) * store(&(a->s13),char,a13) * store(&(a->s14),char,a14) * store(&(a->s15),char,a15) */
{
  return qcp_pack8(a->s0, a->s1, a->s2, a->s3, a->s4, a->s5, a->s6, a->s7);
}

/* vget_high_s8(a): lanes 8..15 of a (called through a frontend macro taking &a) */
int8x8_t qcp_vget_high_s8(const int8x16_t *a)
/*@ With (a0:Z) (a1:Z) (a2:Z) (a3:Z) (a4:Z) (a5:Z) (a6:Z) (a7:Z) (a8:Z) (a9:Z) (a10:Z) (a11:Z) (a12:Z) (a13:Z) (a14:Z) (a15:Z)
    Require store(&(a->s0),char,a0) * store(&(a->s1),char,a1) * store(&(a->s2),char,a2) * store(&(a->s3),char,a3) * store(&(a->s4),char,a4) * store(&(a->s5),char,a5) * store(&(a->s6),char,a6) * store(&(a->s7),char,a7) * store(&(a->s8),char,a8) * store(&(a->s9),char,a9) * store(&(a->s10),char,a10) * store(&(a->s11),char,a11) * store(&(a->s12),char,a12) * store(&(a->s13),char,a13) * store(&(a->s14),char,a14) * store(&(a->s15),char,a15)
    Ensure __return == pack8(a8, a9, a10, a11, a12, a13, a14, a15) && store(&(a->s0),char,a0) * store(&(a->s1),char,a1) * store(&(a->s2),char,a2) * store(&(a->s3),char,a3) * store(&(a->s4),char,a4) * store(&(a->s5),char,a5) * store(&(a->s6),char,a6) * store(&(a->s7),char,a7) * store(&(a->s8),char,a8) * store(&(a->s9),char,a9) * store(&(a->s10),char,a10) * store(&(a->s11),char,a11) * store(&(a->s12),char,a12) * store(&(a->s13),char,a13) * store(&(a->s14),char,a14) * store(&(a->s15),char,a15) */
{
  return qcp_pack8(a->s8, a->s9, a->s10, a->s11, a->s12, a->s13, a->s14, a->s15);
}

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

/* vget_lane_s8(v, 0): lane 0 of v (the only lane used by the kernels; lane must be 0) */
int8_t vget_lane_s8(int8x8_t v, int lane)
/*@ Require lane == 0 && emp
    Ensure __return == lane8(v, 0) && emp */
{
  return qcp_lane8(v, 0);
}
