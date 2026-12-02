#ifndef C34_RUNTIME_H
#define C34_RUNTIME_H
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
struct xnn_qu8_f32_cvt_params {
  struct { int32_t zero_point; float scale; } scalar;
};
#endif
