#include "../contracts/runtime.h"
#include <stdio.h>
#include <string.h>
#include "../spec/compare.c"
static const uint32_t pool[]={0,0x80000000,0x3f800000,0xbf800000,0x7f800000,0xff800000,
 0x7fc00000,0x7fc12345,0x7f812345,0xff812345,1,0x80000001,0x007fffff,0x7f7fffff};
static void one(size_t n,uint32_t a,uint32_t b,int changed) {
 float x[3],y[3]; uint32_t ax[3],by[3];
 for(size_t i=0;i<3;i++){ax[i]=a;by[i]=changed && i<2?a:b;memcpy(x+i,ax+i,4);memcpy(y+i,by+i,4);}
 int r=compare_outputs(x,y,n);
 printf("%zu",n);
 for(size_t i=0;i<n;i++)printf(" %u",ax[i]);
 for(size_t i=0;i<n;i++)printf(" %u",by[i]);
 printf(" %d\n",r);
}
int main(void) {
 one(0,0,1,0);
 for(unsigned i=0;i<sizeof(pool)/sizeof(pool[0]);i++)
  for(unsigned j=0;j<sizeof(pool)/sizeof(pool[0]);j++){
   one(1,pool[i],pool[j],0);one(3,pool[i],pool[j],1);
  }
 return 0;
}
