#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include "qcp_rvv_ptr_ops.h"
static int8_t mem[512], dst[528];
static void emit(const char *op, size_t vl, int scalar, size_t n, const int8_t *in, const int8_t *out) {
 printf("%s %zu %d",op,vl,scalar);
 for(size_t j=0;j<n;j++) printf(" %u",(unsigned)(uint8_t)in[j]);
 printf(" |");
 for(size_t j=0;j<vl;j++) printf(" %u",(unsigned)(uint8_t)out[j]);
 putchar('\n');
}
int main(void) {
 size_t n=__riscv_vsetvl_e8m8((size_t)-1);
 for(size_t avl=1;avl<=3*n+8;avl++) {
   size_t v1=__riscv_vsetvl_e8m8(avl),v2=__riscv_vsetvl_e8m8(avl);
   if(v1!=v2)return 5;
   printf("setvl %zu %zu\n",avl,v1);
 }
 const size_t big[]={((size_t)1)<<31,((size_t)1)<<63,(size_t)-1};
 for(size_t j=0;j<3;j++) printf("setvl %zu %zu\n",big[j],__riscv_vsetvl_e8m8(big[j]));
 for(unsigned cs=0;cs<48;cs++) {
   size_t vl=cs<6?(size_t[]){1,7,8,n/2,n-1,n}[cs]:1+(cs*73)%n;
   int8_t scalar=(int8_t)(cs*37);
   for(size_t j=0;j<n;j++) mem[j]=(int8_t)(cs*19+j*73);
   vint8m8_t x=__riscv_vle8_v_i8m8(mem,n),y;
   memset(dst,85,sizeof(dst));
   y=__riscv_vle8_v_i8m8(mem,vl);__riscv_vse8_v_i8m8(dst,y,vl);
   emit("load",vl,scalar,n,mem,dst);
   y=__riscv_vmax_vx_i8m8(x,scalar,vl);__riscv_vse8_v_i8m8(dst,y,vl);
   emit("max",vl,scalar,n,mem,dst);
   y=__riscv_vmin_vx_i8m8(x,scalar,vl);__riscv_vse8_v_i8m8(dst,y,vl);
   emit("min",vl,scalar,n,mem,dst);
   memset(dst,85,sizeof(dst));__riscv_vse8_v_i8m8(dst,x,vl);
   for(size_t j=vl;j<sizeof(dst);j++)if((uint8_t)dst[j]!=85)return 6;
   emit("store",vl,scalar,n,mem,dst);
   qcp_p_copy_vint8m8_t(&y,&x);__riscv_vse8_v_i8m8(dst,y,n);
   emit("copy",n,scalar,n,mem,dst);
 }
 return 0;
}
