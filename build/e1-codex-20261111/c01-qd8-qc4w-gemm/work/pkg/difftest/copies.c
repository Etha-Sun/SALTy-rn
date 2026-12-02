/* Execute the rule tool's actual copy bodies; no helper is redefined here. */
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <stdio.h>
#ifdef TEST_NEON
#define QCP_XC_ALIASCHECK 1
#include "../proof/lowered/neon/qcp_neon_ptr_ops.h"
#else
#include "../proof/lowered/rvv/qcp_rvv_ptr_ops.h"
#endif
int main(void) {
 const uint32_t patterns[]={0,0x80000000,1,0x80000001,0x7f800000,0xff800000,
  0x7fc12345,0x7f812345,0xffc12345,0x3f800000,0x7fffffff,0xffffffff};
 uint32_t bits[64],outi[64],outf[64];int32_t ints[64];float floats[64],stored[64];
#ifdef TEST_NEON
 const size_t lanes=4;
#else
 const size_t lanes=__riscv_vsetvlmax_e32m4();
 if(lanes!=16 && lanes!=32 && lanes!=64) return 10;
#endif
 for(unsigned round=0;round<16;round++) {
  for(size_t j=0;j<lanes;j++) bits[j]=patterns[(j+round)%12]^(round<12?0:(uint32_t)(j*0x12345u));
  memcpy(ints,bits,lanes*4);memcpy(floats,bits,lanes*4);
#ifdef TEST_NEON
  int32x4_t vi=vld1q_s32(ints),ri;
  float32x4_t vf=vld1q_f32(floats),rf;
  qcp_copy_int32x4_t(&ri,&vi);qcp_copy_float32x4_t(&rf,&vf);
  vst1q_s32((int32_t*)outi,ri);vst1q_f32(stored,rf);
#else
  vint32m4_t vi=__riscv_vle32_v_i32m4(ints,lanes),ri;
  vfloat32m4_t vf=__riscv_vle32_v_f32m4(floats,lanes),rf;
  qcp_p_copy_vint32m4_t(&ri,&vi);qcp_p_copy_vfloat32m4_t(&rf,&vf);
  __riscv_vse32_v_i32m4((int32_t*)outi,ri,lanes);__riscv_vse32_v_f32m4(stored,rf,lanes);
#endif
  memcpy(outf,stored,lanes*4);
  if(memcmp(bits,outi,lanes*4) || memcmp(bits,outf,lanes*4)) return 11;
 }
 printf("PASS copies lanes=%zu rounds=16\n",lanes);return 0;
}
