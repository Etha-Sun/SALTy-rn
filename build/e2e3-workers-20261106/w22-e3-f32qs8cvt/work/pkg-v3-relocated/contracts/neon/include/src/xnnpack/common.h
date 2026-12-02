#ifndef VEKTO_SHIM_XNN_COMMON_H
#define VEKTO_SHIM_XNN_COMMON_H
/* Subset of src/xnnpack/common.h (XNNPACK 867d5a34) used by the kernel: values copied from the original (non-GCC-builtin branch). */
#define XNN_UNLIKELY(condition) (!!(condition))
#define XNN_LIKELY(condition) (!!(condition))
#define XNN_OOB_READS
#endif
