#include "native-neon.h"
#define XNN_ARCH_ARM64 1
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
#define INT32_C(x) x
#define NULL ((void*)0)
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
#define assert(x) qcp_assert(x)
#include "params.h"
#include "../../impl/qs8-vmul-minmax-fp32.A-neon.c"
