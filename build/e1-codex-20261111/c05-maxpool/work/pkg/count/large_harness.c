/* Large-K whole ORIGINAL kernel counterexample. No A/B source edits. */
#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>
#include <math.h>

#if defined(TEST_NEON)
#include <arm_neon.h>
struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };
#define XNN_OOB_READS
#include "../impl/f32-maxpool.A-neon.c"
#define KERNEL test_neon
#else
#include "../impl/f32-maxpool.Bopt-rvv.c"
#define KERNEL test_rvv
#endif

int main(void) {
  const size_t k = (size_t)2147549184ULL;
  _Static_assert(sizeof(size_t) == 8 && sizeof(void*) == 8, "LP64");
  float low[8] = {1,1,1,1,1,1,1,1};
  float high[8] = {100,100,100,100,100,100,100,100};
  float output[4] = {0,7,8,9};
  const float **table = malloc(k * sizeof(*table));
  if (!table) { perror("large pointer table malloc"); return 12; }
  fprintf(stderr, "table_bytes=%zu; fill begins\n", k * sizeof(*table));
  for (size_t j = 0; j < k; ++j) table[j] = low;
  table[k - 1] = high;
  fprintf(stderr, "fill complete; original kernel begins\n");
  struct xnn_f32_minmax_params params;
  params.scalar.min = -INFINITY;
  params.scalar.max = INFINITY;
  KERNEL(1, k, 1, table, 0, 0, output, k * sizeof(*table), 4, &params);
  uint32_t result;
  memcpy(&result, output, 4);
  int guard = output[1] == 7 && output[2] == 8 && output[3] == 9;
  printf("{\"K\":%zu,\"table_bytes\":%zu,\"bits\":\"%08" PRIx32 "\",\"guard_ok\":%s}\n",
         k, k * sizeof(*table), result, guard ? "true" : "false");
  free(table);
  return guard ? 0 : 4;
}
