/* Execute the original XNNPACK helper bodies in a regular local array. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "src/xnnpack/unaligned.h"
int main(void) {
  uint32_t values[] = {0, 1, 255, 256, 32767, 32768, 65535, 65536,
    0x7fffffff, 0x80000000, 0xffffffff, 0x01020304, 0x80808080};
  for (unsigned k = 0; k < sizeof(values)/sizeof(values[0]); ++k)
    for (unsigned off = 0; off < 9; ++off)
      for (unsigned n = 2; n <= 4; n += 2) {
        unsigned char buf[32]; memset(buf, 0xa5, sizeof(buf));
        uint32_t v = values[k];
        if (n == 2) { v = (uint16_t)v; unaligned_store_u16(buf+off, (uint16_t)v); }
        else unaligned_store_u32(buf+off, v);
        for (unsigned i = 0; i < sizeof(buf); ++i)
          if ((i < off || i >= off+n) && buf[i] != 0xa5) return 2;
        printf("%u %u", v, n);
        for (unsigned i = 0; i < n; ++i) printf(" %u", buf[off+i]);
        puts("");
      }
  return 0;
}
