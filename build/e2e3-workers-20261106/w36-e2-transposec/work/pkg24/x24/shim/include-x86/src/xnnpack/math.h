#ifndef VEKTO_SHIM_XNN_MATH_H
#define VEKTO_SHIM_XNN_MATH_H
#include <stdbool.h>
#include <stddef.h>
#include <assert.h>
#include "src/xnnpack/common.h"

XNN_INLINE static size_t min(size_t a, size_t b) {
  return XNN_UNPREDICTABLE(b < a) ? b : a;
}

XNN_INLINE static size_t doz(size_t a, size_t b) {
  return XNN_UNPREDICTABLE(b < a) ? a - b : 0;
}

XNN_INLINE static bool is_po2(size_t n) {
  return (n != 0) && ((n & (n - 1)) == 0);
}
XNN_INLINE static size_t round_down_po2(size_t n, size_t q) {
  assert(is_po2(q));
  return n & -q;
}
#endif
