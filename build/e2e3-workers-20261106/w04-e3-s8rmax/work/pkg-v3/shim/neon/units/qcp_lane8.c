#include "../model.h"

/* lane k of a packed int8x8_t (helper) */
int8_t qcp_lane8(int8x8_t w, int k)
/*@ Require 0 <= k && k < 8 && emp
    Ensure __return == lane8(w, k) && -128 <= __return && __return <= 127 && emp */
{
  return (int8_t)(w >> (8 * k));
}
