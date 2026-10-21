#include "/srv/home/yuechunsun/tools/lean/build/shim-c-next/experiments/kernel-wave3/f16-round/word-lane-arithmetic-v3/original/unit.c"

#include <stdio.h>
int main(void) {
 const uint32_t special[]={0,0x80000000,0x7f800000,0xff800000,0xffc12345,0x7fc12345,0x7f812345,0xff812345,1,0x80000001,0x3f800000,0xbf800000,0x7f7fffff,0xff7fffff,0x477fe000,0x38800000};
 for(unsigned mode=0;mode<4;mode++)for(size_t n=1;n<=96;n++) {
  uint32_t raw[100];float input[100];uint16_t left[96],right[96];
  for(size_t j=0;j<100;j++)raw[j]=mode==0?special[j%16]:mode==1?special[(j+n)%16]:mode==2?(uint32_t)(j*2654435761u+n*7919u):(uint32_t)(0xff000000u+(j*104729u+n));
  memcpy(input,raw,sizeof raw);
  int eq=equivalent(n,input,left,right,0);if(eq!=1)return 3;
  printf("%u %zu",mode,n);for(size_t j=0;j<n;j++){if(left[j]!=right[j])return 4;printf(" %04x",left[j]);}puts("");
 }
 return 0;
}
