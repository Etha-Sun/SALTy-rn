/* Sparse-store differential harness. Unknown cells are neither initialized
 * nor observed. Initialized gap values are observed without reconstruction. */
#include <riscv_vector.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <stddef.h>
int main(void) {
  unsigned vl, n, k, mode;
  long long stride;
  while (scanf("%u %u %u %lld %u", &vl, &n, &k, &stride, &mode) == 5) {
    uint32_t *out = malloc(n * sizeof(uint32_t));
    unsigned char *known = calloc(n,1);
    size_t lanes = __riscv_vsetvlmax_e32m2();
    uint32_t *a = malloc(lanes * sizeof(uint32_t));
    for (unsigned i=0; i<n; ++i) {
      long long x;
      if (scanf("%lld", &x) != 1) return 2;
      if (x >= 0) { out[i]=(uint32_t)x; known[i]=1; }
    }
    for (size_t i=0; i<lanes; ++i) if (scanf("%u", &a[i]) != 1) return 2;
    vuint32m2_t v=__riscv_vle32_v_u32m2(a,lanes);
    if (mode == 0)
      __riscv_vsse32_v_u32m2(out+k,(ptrdiff_t)stride,v,vl);
    else {
      size_t ustride=(size_t)stride;
      __riscv_vsse32_v_u32m2(out+k,ustride,v,vl);
    }
    for (unsigned j=0; j<vl; ++j) known[(long long)k+(stride/4)*j]=1;
    for (unsigned i=0; i<n; ++i) {
      if (known[i]) printf("%u ",out[i]); else printf("-1 ");
    }
    putchar('\n');
    free(a); free(known); free(out);
  }
  return 0;
}
