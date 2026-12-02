#include <stdint.h>
union xnn_qs8_vprelu_scalar_params {
  struct {
    int32_t input_zero_point;
    int32_t slope_zero_point;
    int32_t output_zero_point;
    float positive_multiplier;
    float rprelu_positive_multiplier;
    float negative_multiplier;
    int32_t output_min;
    int32_t output_max;
  } scalar;
};
