/* Unsigned host provider for R53. Calls must satisfy common_contracts.h.
   Compile with -fno-builtin -ffp-contract=off and link libm. */
#include "common_contracts.h"
#include <math.h>

unsigned long long qcp_floor_u64(unsigned long long x) {
  return (unsigned long long) floor((double) x);
}
