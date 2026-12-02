#define XNN_OOB_READS
#include "../common.h"
struct xnn_qs8_add_minmax_params { struct { int8_t a_zero_point; int8_t b_zero_point; int32_t bias; int32_t a_multiplier; int32_t b_multiplier; int32_t shift; int16_t output_zero_point; int8_t output_min; int8_t output_max; } scalar; };
#include KSRC
static int8_t a[N+64], b[N+64], o[N+64];
int main(void){ struct xnn_qs8_add_minmax_params p={{7,-5,0,2,3,2,4,-120,120}};
 for(int i=0;i<N;i++){a[i]=rnd();b[i]=rnd();} test_rvv(N,a,b,o,&p); printf("checksum %u\n",fnv(o,N)); return 0;}
