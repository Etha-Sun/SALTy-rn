/* Frontend/type regression only: the R53-shaped call avoids fp64-to-int. */
#include "common_contracts.h"

int provider_batch_count(long long rows)
/*@ Require 0 < rows && rows <= 16777216 && emp
    Ensure 0 < __return && emp */
{
  int n = qcp_floor_i64((rows + 251) / 252);
  return n;
}

int provider_unsigned_batch_count(unsigned long long rows)
/*@ Require 0 < rows && rows <= 16777216 && emp
    Ensure 0 < __return && emp */
{
  int n = qcp_floor_u64((rows + 251) / 252);
  return n;
}
