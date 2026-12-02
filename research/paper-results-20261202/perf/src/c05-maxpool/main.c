#define XNN_OOB_READS
#include "../common.h"
#include KSRC
static float rows[P*K][C+8]; static const float* indir[P*K]; static float o[P*C+8];
int main(void){ struct xnn_f32_minmax_params p; p.scalar.min=-3.0f; p.scalar.max=3.0f;
 for(int r=0;r<P*K;r++){indir[r]=rows[r]; for(int c=0;c<C;c++) rows[r][c]=(int)(rnd()%23-11)*0.5f;}
 test_rvv(P,K,C,indir,0,0,o,K*sizeof(float*),C*sizeof(float),&p); printf("checksum %u\n",fnv(o,P*C*4)); return 0;}
