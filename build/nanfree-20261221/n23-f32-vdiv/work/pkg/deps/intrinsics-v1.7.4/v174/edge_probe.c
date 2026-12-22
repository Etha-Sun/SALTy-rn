/* Edge semantics exercised independently from the data-driven arithmetic tests. */
#include <riscv_vector.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
int main(void) {
  const size_t n = __riscv_vsetvlmax_e8m2();
  const size_t n32 = __riscv_vsetvlmax_e32m1();
  for (size_t avl=0; avl<=3*n+8; ++avl) {
    size_t v1=__riscv_vsetvl_e8m2(avl);
    size_t v2=__riscv_vsetvl_e8m2(avl);
    if(v1!=v2)return 9;
    printf("%zu %zu\n",avl,v1);
  }
  const size_t big[] = {((size_t)1<<31)-1,(size_t)1<<31,((size_t)1<<63)-1,(size_t)1<<63,(size_t)-1};
  for(size_t i=0;i<sizeof big/sizeof big[0];++i)printf("%zu %zu\n",big[i],__riscv_vsetvl_e8m2(big[i]));
  /* A _tu C intrinsic gives an initialized destination for observing the actual
     reduction instruction at vl=0; the plain C intrinsic does not define a result. */
  int32_t a[128],seed[16],dest[16],got[16];uint16_t ua[128];uint32_t us[16],ud[16],ug[16];
  for(size_t j=0;j<n;j++){a[j]=j+1;ua[j]=j+2;}
  for(size_t j=0;j<n32;j++){seed[j]=777+j;dest[j]=123+j;us[j]=888+j;ud[j]=321+j;}
  volatile size_t zero=0; size_t z=zero;
  vint32m1_t va=__riscv_vle32_v_i32m1(a,n32),vs=__riscv_vle32_v_i32m1(seed,n32),vd=__riscv_vle32_v_i32m1(dest,n32);
  vd=__riscv_vredsum_vs_i32m1_i32m1_tu(vd,va,vs,z);
  __riscv_vse32_v_i32m1(got,vd,n32);
  vuint16m4_t vu=__riscv_vle16_v_u16m4(ua,n);vuint32m1_t ss=__riscv_vle32_v_u32m1(us,n32),dd=__riscv_vle32_v_u32m1(ud,n32);
  dd=__riscv_vwredsumu_vs_u16m4_u32m1_tu(dd,vu,ss,z);
  __riscv_vse32_v_u32m1(ug,dd,n32);
  if(memcmp(got,dest,n32*4) || memcmp(ug,ud,n32*4))return 10;
  return 0;
}
