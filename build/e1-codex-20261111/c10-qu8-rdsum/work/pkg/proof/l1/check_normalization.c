#include <assert.h>
#include <stddef.h>
#include <stdio.h>
#include <stdint.h>
#include "src/xnnpack/normalization.h"
int main(void) {
  size_t nd=2, na=1, axes[6]={0}, shape[6]={2147483648ULL,32};
  xnn_normalize_reduction(&na,axes,&nd,shape);
  printf("nd=%zu axes=%zu axis0=%zu shape=%zu,%zu\n",nd,na,axes[0],shape[0],shape[1]);
  assert(nd==2 && na==1 && axes[0]==0 && shape[0]==2147483648ULL && shape[1]==32);
  return 0;
}
