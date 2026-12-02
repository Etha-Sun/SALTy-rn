/* Harness only: the four included kernel snapshots are unmodified. */
#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <fenv.h>
#define XNN_UNPREDICTABLE(x) (x)
#define XNN_UNLIKELY(x) (x)
#define XNN_LIKELY(x) (x)
struct xnn_f32_minmax_params { struct { float min, max; } scalar; };
#ifdef SIDE_RVV
# ifdef INDIRECT
#  include "../impl/f32-igemm-minmax.Bopt-rvv.c"
# else
#  include "../impl/f32-gemm-minmax.Bopt-rvv.c"
# endif
# define ENTRY test_rvv
#else
# include <arm_neon.h>
# ifdef INDIRECT
#  include "../impl/f32-igemm-minmax.A-neon.c"
# else
#  include "../impl/f32-gemm-minmax.A-neon.c"
# endif
# define ENTRY test_neon
#endif

static int prefix_non_nan;
static float from_bits(uint32_t b) { float x; memcpy(&x,&b,4); return x; }
static uint32_t bits(float x) { uint32_t b; memcpy(&b,&x,4); return b; }
static void read_exact(FILE *f, void *p, size_t n) {
  if (fread(p,1,n,f)!=n) { fprintf(stderr,"short input\n"); exit(2); }
}
/* Independent scalar oracle: logical (row,column,entry,K) order, fused fmaf.
   Propagates NaN through the min->max clamp; final relation is numeric/NaN. */
static float oracle(size_t m,size_t n,size_t k,size_t e,size_t off,size_t nr,
                    const float *a,const float *zero,const uint32_t *pad,
                    const float *w,float lo,float hi) {
  size_t base=(n/nr)*nr*(1+e*k), lane=n%nr;
  float acc=w[base+lane];
  if (isnan(acc)) prefix_non_nan=0;
  for(size_t p=0;p<e;p++) for(size_t j=0;j<k;j++) {
#ifdef INDIRECT
    float x=pad[p]?zero[j]:a[p*(k+off)+off+j];
#else
    float x=a[m*(k+off)+j];
#endif
    acc=fmaf(x,w[base+nr*(1+p*k+j)+lane],acc);
    if (isnan(acc)) prefix_non_nan=0;
  }
  if(isnan(acc)||isnan(hi)||isnan(lo)) return from_bits(0x7fc00000);
  return fmaxf(fminf(acc,hi),lo);
}
int main(int argc,char **argv) {
  if(argc!=2) return 2;
  if(fesetround(FE_TONEAREST)!=0) return 3;
#ifdef SIDE_RVV
  unsigned long frm; __asm__ volatile("csrr %0, frm":"=r"(frm));
  if(frm!=0) return 3;
#else
  unsigned long fpcr; __asm__ volatile("mrs %0, fpcr":"=r"(fpcr));
  if(fpcr!=0) return 3;
#endif
  FILE *fi=fopen(argv[1],"rb"); if(!fi) return 2;
  uint32_t count; read_exact(fi,&count,4);
  for(uint32_t idx=0;idx<count;idx++) {
    prefix_non_nan=1;
    /* mr,nc,K,E,offset-floats,packing NR,cn-stride-floats,row-gap,lo,hi */
    uint32_t h[10]; read_exact(fi,h,sizeof(h));
    size_t mr=h[0], nc=h[1], k=h[2], e=h[3], off=h[4], nr=h[5], cn=h[6];
    assert(mr>0 && mr<=4 && nc>0 && k>0 && e>0 && nr>=8 && cn>=8);
#ifdef INDIRECT
    assert(mr==1);
    size_t an=e*(k+off);
#else
    assert(e==1);
    size_t an=4*(k+off);
#endif
    size_t wn=((nc+nr-1)/nr)*nr*(1+e*k), zn=k+off;
    float *a=malloc(an*4), *w=malloc(wn*4), *z=malloc(zn*4), *wp=malloc(wn*4);
    uint32_t *pad=malloc(e*4);
    assert(a && w && z && wp && pad);
    read_exact(fi,a,an*4); read_exact(fi,z,zn*4); read_exact(fi,w,wn*4); read_exact(fi,pad,e*4);
    void *as=malloc(an*4),*ws=malloc(wn*4),*zs=malloc(zn*4);
    memcpy(as,a,an*4); memcpy(ws,w,wn*4); memcpy(zs,z,zn*4);
    const float **table=malloc(e*sizeof(float*));
    for(size_t p=0;p<e;p++) table[p]=pad[p]?z:a+p*(k+off);
    void *ts=malloc(e*sizeof(float*)); memcpy(ts,table,e*sizeof(float*));
    size_t row=((nc+7)/8)*cn+h[7], cells=4*row;
    uint32_t *raw=malloc((cells+32)*4);
    for(size_t j=0;j<cells+32;j++) raw[j]=0x5a5a5a5a;
    float *out=(float*)(raw+16);
    struct xnn_f32_minmax_params params={{from_bits(h[8]),from_bits(h[9])}};
    struct xnn_f32_minmax_params ps=params;
    /* Execute the original Bopt helper body, with full padded NR8 panels. */
#ifdef SIDE_RVV
    pack_weights(w,wn,wp,wn);
#else
    memcpy(wp,w,wn*4);
#endif
    int pack_ok=memcmp(w,wp,wn*4)==0;
#ifdef INDIRECT
    ENTRY(mr,nc,k*4,e*sizeof(void*),table,wp,out,row*4,cn*4,off*4,z,&params);
#else
    ENTRY(mr,nc,k*4,a,(k+off)*4,wp,out,row*4,cn*4,&params);
#endif
    int guards=1;
    for(size_t j=0;j<16;j++) if(raw[j]!=0x5a5a5a5a || raw[cells+16+j]!=0x5a5a5a5a) guards=0;
    /* Valid NR8 layout: all holes, inactive rows and row padding stay intact. */
    if(nr==8 && cn==8) for(size_t j=0;j<cells;j++)
      if((j/row>=mr || j%row>=nc) && raw[16+j]!=0x5a5a5a5a) guards=0;
    int inputs=memcmp(a,as,an*4)==0 && memcmp(w,ws,wn*4)==0 && memcmp(wp,ws,wn*4)==0 &&
               memcmp(z,zs,zn*4)==0 && memcmp(table,ts,e*sizeof(float*))==0 && memcmp(&params,&ps,sizeof(ps))==0;
    printf("{\"index\":%u,\"bits\":[",idx);
    for(size_t m=0;m<mr;m++) for(size_t n=0;n<nc;n++) printf("%s\"%08x\"",m||n?",":"",bits(out[m*row+n]));
    printf("],\"oracle\":[");
    for(size_t m=0;m<mr;m++) for(size_t n=0;n<nc;n++)
      printf("%s\"%08x\"",m||n?",":"",bits(oracle(m,n,k,e,off,nr,a,z,pad,w,params.scalar.min,params.scalar.max)));
    printf("],\"guards\":%s,\"inputs\":%s,\"pack\":%s,\"prefix_non_nan\":%s}\n",guards?"true":"false",inputs?"true":"false",pack_ok?"true":"false",prefix_non_nan?"true":"false");
    free(a);free(w);free(z);free(wp);free(pad);free(as);free(ws);free(zs);free(table);free(ts);free(raw);
  }
  fclose(fi); return 0;
}
