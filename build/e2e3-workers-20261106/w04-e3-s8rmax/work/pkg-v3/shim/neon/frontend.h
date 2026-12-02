/* Frontend for the kernel unit: replaces <arm_neon.h>, <assert.h>, <stddef.h>, <stdint.h> and the XNNPACK
 * common.h macros (the originals are not on the include path: gcc -nostdinc).
 * No function text of the kernel or of s8-neon.h is changed; only macros and declarations live here. */
#ifndef RMAXNEON_FRONTEND_H
#define RMAXNEON_FRONTEND_H
#include "model.h"
#define NULL 0
#define XNN_INLINE
#define XNN_UNLIKELY(x) (x)
#define assert(x) qcp_assert(x)
#include "decls.h"
/* QCP cannot reuse a by-value struct argument (the callee consumes it): vget_low_s8/vget_high_s8 take the
 * address of their (lvalue) argument and give the vector back unchanged. */
#define vget_low_s8(a) qcp_vget_low_s8(&(a))
#define vget_high_s8(a) qcp_vget_high_s8(&(a))
#endif
