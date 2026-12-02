#include "../model.h"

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
