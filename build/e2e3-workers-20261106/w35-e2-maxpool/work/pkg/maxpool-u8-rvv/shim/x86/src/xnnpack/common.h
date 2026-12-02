#ifndef VEKTO_SHIM_XNN_COMMON_H
#define VEKTO_SHIM_XNN_COMMON_H
/* Subset of src/xnnpack/common.h (XNNPACK 867d5a34), x86-64 gcc/clang branches: values copied from the original. */
#define XNN_ALIGN(alignment) __attribute__((__aligned__(alignment)))
#define XNN_UNALIGNED __attribute__((__aligned__(1)))
#define XNN_OOB_READS
#define XNN_FALLTHROUGH __attribute__((fallthrough));
#define XNN_INLINE inline __attribute__((__always_inline__))
#define XNN_FORCE_REALIZATION(x) __asm volatile("" ::"m"(x));
#endif
