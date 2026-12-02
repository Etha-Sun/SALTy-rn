#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include "qcp_rvv_ptr_ops.h"
static void row(char op, size_t vl, unsigned scalar, const uint8_t *a, const uint8_t *out, size_t k) {
  printf("%c %zu %u",op,vl,scalar);
  for(size_t j=0;j<REG_N;j++) printf(" %u",a[j]);
  printf(" |");
  for(size_t j=0;j<k;j++) printf(" %u",out[j]);
  putchar('\n');
}
int main(void) {
  const size_t avls[]={1,2,3,REG_N-1,REG_N,REG_N+1,2*REG_N-1,2*REG_N,2*REG_N+1,12345,2147483651ULL,9223372036854775807ULL,9223372036854775808ULL,18446744073709551615ULL};
  for(size_t k=0;k<sizeof(avls)/sizeof(avls[0]);k++)
    printf("V %zu %zu\n",avls[k],__riscv_vsetvl_e8m8(avls[k]));
  const size_t lengths[]={1,2,REG_N/2-1,REG_N/2,REG_N/2+1,REG_N-1,REG_N};
  const unsigned scalars[]={0,1,127,128,200,254,255};
  uint8_t memory[REG_N+7],out[REG_N+16];
  for(unsigned seed=0;seed<9;seed++) {
    for(size_t j=0;j<sizeof(memory);j++)memory[j]=(uint8_t)(seed*73+j*19);
    vuint8m8_t a=__riscv_vle8_v_u8m8(memory+3,REG_N),copy;
    qcp_p_copy_vuint8m8_t(&copy,&a);
    __riscv_vse8_v_u8m8(out,copy,REG_N);row('C',REG_N,0,memory+3,out,REG_N);
    for(size_t ki=0;ki<sizeof(lengths)/sizeof(lengths[0]);ki++) {
      size_t vl=lengths[ki];
      vuint8m8_t loaded=__riscv_vle8_v_u8m8(memory+3,vl);
      __riscv_vse8_v_u8m8(out,loaded,vl);row('L',vl,0,memory+3,out,vl);
      memset(out,85,sizeof(out));
      __riscv_vse8_v_u8m8(out+5,a,vl);
      for(size_t j=0;j<5;j++)if(out[j]!=85)return 8;
      for(size_t j=5+vl;j<sizeof(out);j++)if(out[j]!=85)return 9;
      row('S',vl,0,memory+3,out+5,vl);
      for(size_t si=0;si<sizeof(scalars)/sizeof(scalars[0]);si++) {
        unsigned sc=scalars[si];
        vuint8m8_t mx=__riscv_vmaxu_vx_u8m8(a,(uint8_t)sc,vl);
        __riscv_vse8_v_u8m8(out,mx,vl);row('M',vl,sc,memory+3,out,vl);
        vuint8m8_t mn=__riscv_vminu_vx_u8m8(a,(uint8_t)sc,vl);
        __riscv_vse8_v_u8m8(out,mn,vl);row('m',vl,sc,memory+3,out,vl);
      }
    }
  }
  return 0;
}
