/* Execute the unsigned provider body and compare with the pinned real libm. */
#include "common_contracts.h"
#include <stdio.h>
#include <math.h>
#include <fenv.h>
#include <float.h>
#include <limits.h>
#include <dlfcn.h>

static double (*volatile real_floor)(double) = floor;
int main(int argc, char **argv) {
  _Static_assert(sizeof(double) == 8 && DBL_MANT_DIG == 53 && DBL_MAX_EXP == 1024,
                 "IEEE binary64 is required");
  _Static_assert(ULLONG_MAX == 18446744073709551615ULL, "64-bit unsigned long long is required");
  if (argc != 2) return 1;
  void *lib = dlopen(argv[1], RTLD_NOW);
  if (!lib || dlsym(lib, "floor") != (void *)real_floor) return 2;
  int modes[] = {FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO};
  unsigned long long x;
  while (scanf("%llu", &x) == 1) {
    if (x > 9007199254740991ULL) return 3;
    for (unsigned j = 0; j < 4; ++j) {
      if (fesetround(modes[j])) return 4;
      unsigned long long result = qcp_floor_u64(x);
      unsigned long long reference = (unsigned long long)real_floor((double)x);
      printf("%llu %u %llu %llu\n", x, j, result, reference);
    }
  }
  return dlclose(lib) ? 5 : 0;
}
