#define XNN_OOB_READS
#include "../common.h"
struct xnn_qs8_cvt_params { struct { int16_t input_zero_point; int32_t multiplier; int16_t output_zero_point; } scalar; };
#include KSRC
static int8_t a[N+64], o[N+64];
int main(void){ struct xnn_qs8_cvt_params p={{3,200,-5}};
 for(int i=0;i<N;i++){a[i]=rnd();} test_rvv(N,a,o,&p); printf("checksum %u\n",fnv(o,N)); return 0;}
