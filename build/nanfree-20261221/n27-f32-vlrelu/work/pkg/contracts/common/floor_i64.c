/* Host provider for R53. Compile with -fno-builtin -ffp-contract=off and link libm.
   Calls must satisfy the range in common_contracts.h. */
#include "common_contracts.h"
#include <math.h>

long long qcp_floor_i64(long long x) {
  return (long long) floor((double) x);
}
