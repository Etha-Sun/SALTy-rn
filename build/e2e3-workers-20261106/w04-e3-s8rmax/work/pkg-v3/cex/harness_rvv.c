#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
void xnn_s8_rmax_ukernel__rvv_u8v(size_t batch, const int8_t* input, int8_t* output, const void* params);

static int8_t ref(size_t n, const int8_t* in, int8_t init) {
  int8_t m = init;
  for (size_t i = 0; i < n; i++) {
    if (in[i] > m) m = in[i];
  }
  return m;
}

int main(int argc, char** argv) {
  size_t n = (size_t)atoi(argv[1]);
  int8_t fill = (int8_t)atoi(argv[2]);
  int8_t init = (int8_t)atoi(argv[3]);
  int8_t* in = malloc(n);
  memset(in, fill, n);
  int8_t out = init;
  int8_t exp = ref(n, in, init);
  xnn_s8_rmax_ukernel__rvv_u8v(n, in, &out, 0);
  printf("batch=%zu fill=%d init=%d expected=%d rvv=%d %s\n", n, fill, init, exp, out,
         out == exp ? "OK" : "MISMATCH");
  return out != exp;
}
