#include "/srv/home/yuechunsun/tools/lean/build/shim-c-next/experiments/kernel-wave3/f16-round/word-lane-arithmetic-v1/original/unit.c"
#include <stdio.h>
int main(void) {
  const uint32_t cases[4]={UINT32_C(0xffc12345),UINT32_C(0x80000000),UINT32_C(0x7f800000),0};
  const uint16_t expected[4]={UINT16_C(0xfe00),UINT16_C(0x8000),UINT16_C(0x7c00),0};
  int failed=0;
  for (unsigned i=0;i<4;i++) {
    uint32_t words[4]={cases[i],cases[i],cases[i],cases[i]};
    float input[4]; memcpy(input,words,sizeof input);
    uint16_t left[1]={0},right[1]={0};
    int equal=equivalent(1,input,left,right,0);
    printf("%08x neon=%04x rvv=%04x expected=%04x equal=%d\n",cases[i],left[0],right[0],expected[i],equal);
    failed|=(left[0]!=expected[i] || right[0]!=expected[i] || equal!=1);
  }
  return failed;
}
