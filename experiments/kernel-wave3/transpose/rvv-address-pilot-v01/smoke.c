/* Finite executable regression only; this is not a program-equivalence proof. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "original/u32_shim.c"
#include "original/neon.c"
#define test_rvv original_rvv
#include "original/rvv.c"
#undef test_rvv
#define test_rvv variant_rvv
#include "draft/plain/rvv.c"
#undef test_rvv
int main(void) {
  const size_t widths[]={1,2,3,4,7,31,32,33,63,64,65};
  const size_t heights[]={1,2,3,4,5,7};
  size_t cases=0;
  for(size_t wi=0;wi<sizeof(widths)/sizeof(widths[0]);wi++)
  for(size_t hi=0;hi<sizeof(heights)/sizeof(heights[0]);hi++)
  for(size_t ip=0;ip<2;ip++) for(size_t op=0;op<2;op++) {
    size_t w=widths[wi],h=heights[hi],is=w+ip*3,os=h+op*2;
    size_t ni=h*is+1,no=w*os;
    uint32_t *src=malloc(ni*4),*saved=malloc(ni*4),*a=malloc((no+2)*4),*b=malloc((no+2)*4),*c=malloc((no+2)*4),*ref=malloc((no+2)*4);
    assert(src&&saved&&a&&b&&c&&ref);
    for(size_t i=0;i<ni;i++)src[i]=(uint32_t)(0x9e3779b9u*(uint32_t)(i+1)^(uint32_t)(w*17+h));
    memcpy(saved,src,ni*4);
    for(size_t i=0;i<no+2;i++)a[i]=b[i]=c[i]=ref[i]=(uint32_t)(0xdead0000u+(uint32_t)i);
    for(size_t x=0;x<w;x++)for(size_t y=0;y<h;y++)ref[1+x*os+y]=src[y*is+x];
    test_neon(src,a+1,is*4,os*4,w,h);
    original_rvv(src,b+1,is*4,os*4,w,h);
    variant_rvv(src,c+1,is*4,os*4,w,h);
    assert(memcmp(a,ref,(no+2)*4)==0);
    assert(memcmp(b,ref,(no+2)*4)==0);
    assert(memcmp(c,ref,(no+2)*4)==0);
    assert(memcmp(src,saved,ni*4)==0);
    free(src);free(saved);free(a);free(b);free(c);free(ref);cases++;
  }
  printf("%zu finite cases passed, full output/padding/canaries/input checked\n",cases);
  return 0;
}
