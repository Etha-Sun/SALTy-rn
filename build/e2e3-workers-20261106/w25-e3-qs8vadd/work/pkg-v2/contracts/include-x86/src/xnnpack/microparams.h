#ifndef VEKTO_SHIM_XNN_MICROPARAMS_H
#define VEKTO_SHIM_XNN_MICROPARAMS_H
struct xnn_qs8_add_minmax_params {
  struct {
    int8_t a_zero_point;
    int8_t b_zero_point;
    int32_t bias;
    int32_t a_multiplier;
    int32_t b_multiplier;
    int32_t shift;
    int16_t output_zero_point;
    int8_t output_min;
    int8_t output_max;
  } scalar;
};
#endif
