#include "frontend.h"

size_t __riscv_vsetvl_e8m8(size_t avl)
/*@ Require 0 < avl && avl <= INT64_MAX && emp
    Ensure vsetvl_rel(512, avl@pre, __return) && 1 <= __return && __return <= avl@pre && emp */
{
  if (avl < 512) {
    return avl;
  }
  return 512;
}
