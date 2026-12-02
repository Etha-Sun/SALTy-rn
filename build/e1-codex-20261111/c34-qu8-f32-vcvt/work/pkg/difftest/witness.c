#include "../contracts/runtime.h"
#include <string.h>
#ifdef TEST_NEON
#include <arm_neon.h>
#include "../impl/qu8-f32-vcvt.A-neon.c"
#define KERNEL test_neon
#else
#include <riscv_vector.h>
#include "../impl/qu8-f32-vcvt.Bopt-rvv.c"
#define KERNEL test_rvv
#endif
int main(void) {
 uint8_t input[8]={0}; float output[1]={-1.0f};
 struct xnn_qu8_f32_cvt_params params={.scalar={.zero_point=0,.scale=1.0f}};
 KERNEL(1,input,output,&params);
 uint32_t u; memcpy(&u,output,4); return u!=0;
}
