#ifndef VEKTO_SHIM_XNN_COMMON_H
#define VEKTO_SHIM_XNN_COMMON_H
/* Subset of src/xnnpack/common.h (XNNPACK 867d5a34) used by the kernels: values copied from the original. */
#define XNN_INLINE inline
#define XNN_UNLIKELY(condition) (!!(condition))
#define XNN_LIKELY(condition) (!!(condition))
#define XNN_OOB_READS
#define XNN_LOG2_SIZEOF_FLOAT 2
#define XNN_COMPILER_HAS_FEATURE(builtin) 0
#define XNN_ALIGN(alignment) __attribute__((__aligned__(alignment)))
#define XNN_FALLTHROUGH __attribute__((fallthrough));
#define XNN_FORCE_REALIZATION(x) __asm volatile("" ::"m"(x));
#endif
