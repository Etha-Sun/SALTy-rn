/* Real original kernel bodies, no intrinsic shim or source transformation. */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define XNN_OOB_READS
#ifdef TEST_NEON
#include <arm_neon.h>
#include "../impl/f32-argmaxpool.A-neon.c"
#define DUT test_neon
#else
#include "../impl/f32-argmaxpool.Bopt-rvv.c"
#define DUT test_rvv
#endif

static float from_bits(uint32_t b) { float x; memcpy(&x, &b, 4); return x; }
static uint32_t bits(float x) { uint32_t b; memcpy(&b, &x, 4); return b; }
static void *alloc(size_t n) { void *p = malloc(n); if (!p) exit(4); return p; }
static unsigned read_u(void) { unsigned x; if (scanf("%u", &x) != 1) exit(2); return x; }

int main(void) {
  unsigned count=read_u();
  for (unsigned t=0;t<count;t++) {
    size_t p=read_u(), k=read_u(), c=read_u(), off=read_u(), step=read_u();
    size_t og=read_u(), ig=read_u(), nr=read_u();
    if (!p || !k || !c || p>8 || k>100 || c>1024 || nr>p*k) return 2;
    size_t rn=off+(p-1)*step+c+4, nt=p*k;
    unsigned *map=alloc(nt*sizeof(*map));
    for (size_t j=0;j<nt;j++) { map[j]=read_u(); if (map[j]>=nr) return 2; }
    float *rows=alloc(nr*rn*4), *rows_copy=alloc(nr*rn*4);
    for (size_t j=0;j<nr*rn;j++) { unsigned v; if (scanf("%x",&v)!=1) return 2; rows[j]=from_bits(v); }
    memcpy(rows_copy,rows,nr*rn*4);
    const float **table=alloc(nt*sizeof(*table));
    for (size_t j=0;j<nt;j++) table[j]=rows+(size_t)map[j]*rn;
    size_t on=32+p*(c+og), in=32+p*(c+ig);
    float *o=alloc(on*4); uint32_t *ix=alloc(in*4);
    for (size_t j=0;j<on;j++) o[j]=from_bits(0x4a123456);
    for (size_t j=0;j<in;j++) ix[j]=0xa5a5a5a5;
    DUT(p,k,c,table,off*4,step*4,o+16,ix+16,k*sizeof(*table),(c+og)*4,(c+ig)*4);
    printf("CASE %u %zu %zu\n",t,p,c);
    for (size_t pixel=0;pixel<p;pixel++) for (size_t j=0;j<c;j++)
      printf("%08x %08x\n",bits(o[16+pixel*(c+og)+j]),ix[16+pixel*(c+ig)+j]);
    int frame=memcmp(rows,rows_copy,nr*rn*4)==0;
    for (size_t j=0;j<nt;j++) frame &= table[j]==rows+(size_t)map[j]*rn;
    for (size_t j=0;j<on;j++) {
      int active=j>=16 && (j-16)/(c+og)<p && (j-16)%(c+og)<c;
      if (!active && bits(o[j])!=0x4a123456) frame=0;
    }
    for (size_t j=0;j<in;j++) {
      int active=j>=16 && (j-16)/(c+ig)<p && (j-16)%(c+ig)<c;
      if (!active && ix[j]!=0xa5a5a5a5) frame=0;
    }
    printf("FRAME %d\n",frame);
    free(map); free(rows); free(rows_copy); free(table); free(o); free(ix);
    if (!frame) return 5;
  }
  return 0;
}
