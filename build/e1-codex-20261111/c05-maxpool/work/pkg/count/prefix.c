/* Count prefix probe, not a large-K whole-kernel execution. */
#include <stdint.h>
#include <stddef.h>
#include <limits.h>
#include <inttypes.h>
#include <stdio.h>

_Static_assert(sizeof(int) == 4, "32-bit int");
_Static_assert(sizeof(size_t) == 8, "64-bit size_t");
_Static_assert(sizeof(ptrdiff_t) == 8, "64-bit ptrdiff_t");
_Static_assert(sizeof(void*) == 8, "64-bit pointers");

int main(void) {
  uint64_t k;
  while (scanf("%" SCNu64, &k) == 1) {
    int narrowed = (int)(size_t)k;
    ptrdiff_t wide = (ptrdiff_t)(size_t)k;
    /* Compute the potentially overflowing subtraction in a wider type;
       only evaluate the original int expression when it is defined. */
    int64_t math32 = (int64_t)narrowed - 9;
    int defined32 = math32 >= INT_MIN && math32 <= INT_MAX;
    printf("{\"K\":%" PRIu64 ",\"cast32\":%d,\"subtraction32_defined\":%s,",
           k, narrowed, defined32 ? "true" : "false");
    if (defined32) {
      int original_k = (int)(size_t)k - 9;
      printf("\"original_init\":%d,\"original_enters\":%s,", original_k,
             original_k > 0 ? "true" : "false");
    } else printf("\"original_init\":null,\"original_enters\":null,");
    /* The probe's supplied cases all fit PTRDIFF_MAX. */
    if (k > (uint64_t)PTRDIFF_MAX) return 2;
    size_t fixed_k = k > 9 ? (size_t)k - 9 : 0;
    printf("\"cast64\":%" PRId64 ",\"fixed_init\":%" PRId64 ",\"fixed_enters\":%s}\n",
           (int64_t)wide, (int64_t)fixed_k, fixed_k > 0 ? "true" : "false");
  }
  return ferror(stdin) ? 1 : 0;
}
