#define XNN_OOB_READS
#include "../common.h"
#include KSRC
static uint8_t a[N+64], o[N+64];
int main(void){ struct xnn_u8_minmax_params p; p.scalar.min=20; p.scalar.max=200;
 for(int i=0;i<N;i++){a[i]=rnd();} test_rvv(N,a,o,&p); printf("checksum %u\n",fnv(o,N)); return 0;}
