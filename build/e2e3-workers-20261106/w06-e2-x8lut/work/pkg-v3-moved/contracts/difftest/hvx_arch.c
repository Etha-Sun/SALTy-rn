/* prints the __HVX_ARCH__ / __HVX_LENGTH__ values the compile flags give (for the ledger) */
#include <stdio.h>
int main(void) {
#ifdef __HVX_ARCH__
  printf("__HVX_ARCH__=%d\n", (int)__HVX_ARCH__);
#else
  printf("__HVX_ARCH__ undefined\n");
#endif
#ifdef __HVX_LENGTH__
  printf("__HVX_LENGTH__=%d\n", (int)__HVX_LENGTH__);
#else
  printf("__HVX_LENGTH__ undefined\n");
#endif
#ifdef __HEXAGON_ARCH__
  printf("__HEXAGON_ARCH__=%d\n", (int)__HEXAGON_ARCH__);
#endif
  return 0;
}
