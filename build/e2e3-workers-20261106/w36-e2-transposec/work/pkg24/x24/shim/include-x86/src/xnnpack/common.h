#ifndef VEKTO_SHIM_XNN_COMMON_H
#define VEKTO_SHIM_XNN_COMMON_H
#define XNN_INLINE inline
#define XNN_UNPREDICTABLE(condition) (!!(condition))
#define XNN_OOB_READS
#define XNN_ALIGN(alignment) __attribute__((__aligned__(alignment)))
#endif
