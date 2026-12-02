#define XNN_OOB_READS
#include "../common.h"
#include KSRC
static int8_t a[N+64], o[N+64];
int main(void){ struct xnn_qs8_lrelu_params p={{8,256,64,-4}};
 for(int i=0;i<N;i++){a[i]=rnd();} test_rvv(N,a,o,&p); printf("checksum %u\n",fnv(o,N)); return 0;}
