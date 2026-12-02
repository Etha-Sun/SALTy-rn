#define XNN_OOB_READS
#define XNN_LIKELY(x) (__builtin_expect(!!(x),1))
#define XNN_UNLIKELY(x) (__builtin_expect(!!(x),0))
#include "../common.h"
#include KSRC
#define OUTW (G*(NC+2)*(KC+2)+G*EB+64)
static uint32_t w[G*NC*KC+64], bias[G*NC+64], out[OUTW];
int main(void){
 for(size_t i=0;i<G*NC*KC;i++) w[i]=rnd()|1; for(size_t i=0;i<G*NC;i++) bias[i]=rnd()|1;
 for(size_t i=0;i<OUTW;i++) out[i]=0xDEADBEEF;
 test_rvv(G,NC,KC,2,1,1,w,bias,NULL,out,EB*4,NULL); printf("checksum %u\n",fnv(out,OUTW*4)); return 0;}
