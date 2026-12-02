#define _GNU_SOURCE
#include <arm_neon.h>
#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <stdio.h>
#include <sys/mman.h>
#include "src/xnnpack/common.h"
#include "src/xnnpack/math.h"
#include "src/xnnpack/microparams.h"
#include "src/qu8-rdsum/gen/qu8-rdsum-7p7x-neon-u16.c"
int main(int argc,char **argv) {
 assert(argc==2);
 const size_t rows=strtoull(argv[1],0,10),stride=32;
 size_t n=rows*stride+64;
 uint8_t *in=mmap(0,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
 assert(in!=MAP_FAILED);in[0]=1;
 uint8_t zero[64]={0};uint32_t out[32]={0};struct xnn_qs8_rsum_params p={0};
 xnn_qu8_rdsum_ukernel_7p7x__neon_u16(rows,32,in,stride,zero,out,&p);
 printf("{\"rows\":%zu,\"first\":%u,\"expected\":1}\n",rows,out[0]);
 for(int i=1;i<32;i++)assert(out[i]==0);
 munmap(in,n);return 0;
}
