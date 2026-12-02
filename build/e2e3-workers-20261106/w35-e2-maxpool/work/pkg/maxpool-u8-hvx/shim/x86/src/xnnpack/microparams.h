#ifndef VEKTO_SHIM_XNN_MICROPARAMS_H
#define VEKTO_SHIM_XNN_MICROPARAMS_H
/* Subset of src/xnnpack/microparams.h (XNNPACK 867d5a34): struct definitions copied from the original (lines 135-147). */
struct xnn_s8_minmax_params {
  struct {
    int32_t min;
    int32_t max;
  } scalar;
};
struct xnn_u8_minmax_params {
  struct {
    uint32_t min;
    uint32_t max;
  } scalar;
};
#endif
