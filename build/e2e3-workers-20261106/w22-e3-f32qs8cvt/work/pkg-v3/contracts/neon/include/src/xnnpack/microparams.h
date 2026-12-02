#ifndef VEKTO_SHIM_XNN_MICROPARAMS_H
#define VEKTO_SHIM_XNN_MICROPARAMS_H
/* Subset of src/xnnpack/microparams.h (XNNPACK 867d5a34): struct definition copied from the original (line 465). `restrict` is
 * dropped (QCP's C front end has no restrict). */
#define restrict
struct xnn_f32_qs8_cvt_params {
  struct {
    float scale;
    int16_t output_zero_point;
  } scalar;
};
#endif
