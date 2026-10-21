#include "/srv/home/yuechunsun/tools/lean/build/shim-c-next/experiments/kernel-wave3/f16-round/word-lane-arithmetic-v1/case/arithmetic.c"
#include <stdio.h>
int main(void) {
  const uint32_t cases[4]={UINT32_C(0xffc12345),UINT32_C(0x80000000),UINT32_C(0x7f800000),0};
  const uint16_t expected[4]={UINT16_C(0xfe00),UINT16_C(0x8000),UINT16_C(0x7c00),0};
  int failed=0;
  for (unsigned i=0;i<4;i++) {
    uint16_t l=ar_neon_halfword(cases[i]),r=ar_rvv_halfword(cases[i]);
    printf("%08x neon=%04x rvv=%04x expected=%04x equal=%d\n",cases[i],l,r,expected[i],ar_halfword_equal(cases[i]));
    failed|=(l!=expected[i] || r!=expected[i]);
  }
  return failed;
}
