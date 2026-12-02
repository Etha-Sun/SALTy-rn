/* Ordinary initialized buffers. The table contains K valid references to one
   readable input row; all input/output allocations are disjoint. */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define XNN_OOB_READS
#ifdef TEST_NEON
#include <arm_neon.h>
#include "../impl/f32-argmaxpool.A-neon.c"
#define DUT test_neon
#else
#include "../impl/f32-argmaxpool.Bopt-rvv.c"
#define DUT test_rvv
#endif
int main(void) {
  const size_t k = ((size_t)1 << 31) + 1;
  const float row[8] = {1,1,1,1,1,1,1,1};
  const float **table = malloc(k * sizeof(*table));
  if (!table) return 4;
  /* Volatile writes make initialization of every table element observable. */
  const float *volatile *init = table;
  for (size_t j=0; j<k; j++) init[j] = row;
  uint32_t initial=0x4a123456;
  float out[8]; uint32_t ix[8];
  for (size_t j=0; j<8; j++) {memcpy(out+j,&initial,4);ix[j]=0xa5a5a5a5;}
  DUT(1,k,1,table,0,0,out,ix,k*sizeof(*table),4,4);
  uint32_t bits;memcpy(&bits,out,4);
  printf("K %zu TABLE %zu\n%08x %08x\n",k,k*sizeof(*table),bits,ix[0]);
  int frame=table[0]==row && table[k-1]==row;
  for (size_t j=1; j<8; j++) {uint32_t b;memcpy(&b,out+j,4);frame &= b==initial && ix[j]==0xa5a5a5a5;}
  printf("FRAME %d\n",frame);
  free(table);
#ifdef TEST_NEON
  return !(frame && bits==0x4a123456 && ix[0]==0xa5a5a5a5);
#else
  return !(frame && bits==0x3f800000 && ix[0]==0);
#endif
}
