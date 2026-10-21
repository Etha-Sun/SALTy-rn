#include "spec.h"

 
void proof_f32_tail_bits(size_t b) {
  switch (b) { case 0: break; case 4: break; case 8: break; case 12: break; }
}

#include "base.c"
#include "float_ops.c"
#include "representation.c"
#include "sqrt.c"
#include "neon.c"
#include "rvv.c"
#include "harness.c"
