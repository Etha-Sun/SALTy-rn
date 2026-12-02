/* v1.6.1 ACLE host bodies for the flat-contract tuple providers. */
#ifndef NEON_TUPLE_HELPERS_H
#define NEON_TUPLE_HELPERS_H
#include <arm_neon.h>
static inline void qcpo_tuple_get_uint32x2x2_t(uint32x2_t *dst, const uint32x2x2_t *src, int component) { *dst = src->val[component]; }
static inline void qcpo_tuple_set_uint32x2x2_t(uint32x2x2_t *dst, const uint32x2_t *src, int component) { dst->val[component] = *src; }
#endif
