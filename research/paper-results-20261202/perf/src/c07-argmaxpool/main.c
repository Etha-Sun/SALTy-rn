#define XNN_OOB_READS
#include "../common.h"
#include KSRC
static float rows[P*K][C+8]; static const float* indir[P*K]; static float o[P*C+8]; static uint32_t ix[P*C+8];
int main(void){
 for(int r=0;r<P*K;r++){indir[r]=rows[r]; for(int c=0;c<C;c++) rows[r][c]=(int)(rnd()%23-11)*0.5f;}
 test_rvv(P,K,C,indir,0,0,o,ix,K*sizeof(float*),C*sizeof(float),C*sizeof(uint32_t)); printf("checksum %u\n",fnv(o,P*C*4)^fnv(ix,P*C*4)); return 0;}
