#ifndef VEKTO_SHIM_XNN_COMMON_H
#define VEKTO_SHIM_XNN_COMMON_H
/* Subset of src/xnnpack/common.h (XNNPACK 867d5a34). XNN_UNLIKELY/XNN_INLINE: the value-preserving forms
   (original: __builtin_expect(!!(c), 0); inline __attribute__((__always_inline__))). */
#define XNN_INLINE inline
#define XNN_UNLIKELY(condition) (!!(condition))
#define XNN_LIKELY(condition) (!!(condition))
#define XNN_LOG2_SIZEOF_FLOAT 2
#define XNN_OOB_READS
#define XNN_COMPILER_HAS_FEATURE(builtin) 0
#define XNN_ALIGN(alignment) __attribute__((__aligned__(alignment)))
#define XNN_FALLTHROUGH __attribute__((fallthrough));
#endif
