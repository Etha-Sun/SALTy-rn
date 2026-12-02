/* Original kernels are included byte-for-byte; only the harness is new. */
#include <stdio.h>
#include <stdint.h>
#include <stddef.h>
#include <assert.h>
#include <string.h>
#ifdef ISA_NEON
#include <arm_neon.h>
struct xnn_f32_minmax_params { struct {float min, max;} scalar; };
#define XNN_OOB_READS
#define XNN_UNPREDICTABLE(x) (x)
#define XNN_UNLIKELY(x) (x)
#include "../impl/f32-dwconv-minmax.A-neon.c"
#define KERNEL test_neon
#else
#include "../impl/f32-dwconv-minmax.Bopt-rvv.c"
#define KERNEL test_rvv
#endif
static float frombits(uint32_t u) {float f; memcpy(&f,&u,4); return f;}
static uint32_t bits(float f) {uint32_t u; memcpy(&u,&f,4); return u;}
int main(void) {
 unsigned id,mode,n,width,offset,pixelstep,gap,sentinel;
 while (scanf("%u%u%u%u%u%u%u%u",&id,&mode,&n,&width,&offset,&pixelstep,&gap,&sentinel)==8) {
  assert(n>0 && n<=65 && width>0 && width<=3 && offset+width*pixelstep+n<128);
  float rows[9][128]={0}, zero[128]={0}, weights[512]={0}, out[256];
  const float *indir[9];
  struct xnn_f32_minmax_params params={{-33554432.0f,33554432.0f}};
  for(unsigned i=0;i<256;i++) out[i]=frombits(0x4f123456);
  for(unsigned r=0;r<9;r++) {
   indir[r]=(sentinel && r%3==1)?zero:rows[r];
   for(unsigned j=0;j<128;j++) rows[r][j]=(mode==0)?1.0f:0.0f;
  }
  if(mode==0) { /* identical all-zero weights, geometry/store control */ }
  if(mode==1) {for(unsigned j=0;j<128;j++) rows[0][j]=1.0f;weights[4]=2.0f;}
  for(unsigned j=0;j<4;j++) {
   if(mode==2) {weights[j]=16777216.0f;weights[8+j]=1;weights[12+j]=1;
    rows[1][j]=-16777216.0f;rows[2][j]=1;}
   if(mode==3) weights[j]=frombits(0x7fc00000);
  }
  if(mode==4) params.scalar.min=frombits(0x7fc00000);
  if(mode==5) params.scalar.max=frombits(0x7fc00000);
  if(mode==6) { /* finite exact-integer logical packed4 data */
   for(unsigned base=0;base<n;base+=4) for(unsigned j=0;j<4;j++)
    for(unsigned tap=0;tap<4;tap++) weights[base*4+tap*4+j]=(float)((int)((base+j+tap+id)%5)-2);
   for(unsigned r=0;r<9;r++) for(unsigned j=0;j<128;j++) rows[r][j]=(float)((int)((r+j+id)%7)-3);
  }
  KERNEL(n,width,indir,weights,out,3*sizeof(float*),gap*4,offset*4,pixelstep*4,zero,&params);
  printf("%u",id);
  for(unsigned i=0;i<width*(n+gap);i++) printf(" %08x",bits(out[i]));
  putchar('\n');
 }
 return 0;
}
