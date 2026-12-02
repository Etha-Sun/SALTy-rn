#include "../model.h"

int8_t qcp_lane8(int8x8_t w, int k)
/*@ Require 0 <= k && k < 8 && emp
    Ensure __return == lane8(w, k) && -128 <= __return && __return <= 127 && emp */;

/* vget_lane_s8(v, 0): lane 0 of v (the only lane used by the kernels; lane must be 0) */
int8_t vget_lane_s8(int8x8_t v, int lane)
/*@ Require lane == 0 && emp
    Ensure __return == lane8(v, 0) && emp */
{
  return qcp_lane8(v, 0);
}
