#include "../model.h"

/* scalar signed max (helper) */
int8_t qcp_max_s8(int8_t x, int8_t y)
/*@ Require -128 <= x && x <= 127 && -128 <= y && y <= 127 && emp
    Ensure __return == zmax(x, y) && emp */
{
  return x > y ? x : y;
}
