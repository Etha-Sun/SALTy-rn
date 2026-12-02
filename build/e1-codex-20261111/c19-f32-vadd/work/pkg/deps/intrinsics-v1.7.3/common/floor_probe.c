/* Real libm calls: no builtin or inline replacement is permitted. */
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <math.h>
#include <fenv.h>
#include <float.h>
#include <dlfcn.h>

static double (*volatile real_floor)(double) = floor;
int main(int argc, char **argv) {
  _Static_assert(sizeof(double) == 8 && DBL_MANT_DIG == 53 && DBL_MAX_EXP == 1024,
                 "IEEE binary64 is required");
  if (argc != 2) return 1;
  void *lib = dlopen(argv[1], RTLD_NOW);
  if (!lib || dlsym(lib, "floor") != (void *)real_floor) return 2;
  int modes[] = { FE_TONEAREST, FE_DOWNWARD, FE_UPWARD, FE_TOWARDZERO };
  int64_t n;
  while (scanf("%" SCNd64, &n) == 1) {
    for (unsigned j = 0; j < 4; ++j) {
      if (fesetround(modes[j])) return 3;
      double x = (double)n;
      double y = real_floor(x);
      uint64_t bx, by;
      memcpy(&bx, &x, 8); memcpy(&by, &y, 8);
      printf("%" PRId64 " %u %" PRIu64 " %" PRIu64 "\n", n, j, bx, by);
    }
  }
  /* Numerical equality in the QCP header also permits negative zero. */
  double x = -0.0, y = real_floor(x);
  uint64_t bx, by;
  memcpy(&bx, &x, 8); memcpy(&by, &y, 8);
  printf("zero 0 %" PRIu64 " %" PRIu64 "\n", bx, by);
  return dlclose(lib) ? 4 : 0;
}
