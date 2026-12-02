#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
void KERNEL(size_t batch, const float* input, float* output, const void* params);
/* stdin binary: repeated [u32 n][u32 init][n x u32]; stdout: u32 result bits per case */
int main(void) {
  uint32_t hdr[2];
  while (fread(hdr, 4, 2, stdin) == 2) {
    uint32_t n = hdr[0];
    uint32_t* buf = malloc(4 * (n + 64));
    memset(buf, 0, 4 * (n + 64));
    if (fread(buf, 4, n, stdin) != n) return 3;
    uint32_t out = hdr[1];
    KERNEL(n * 4, (const float*)buf, (float*)&out, 0);
    fwrite(&out, 4, 1, stdout);
    free(buf);
  }
  return 0;
}
