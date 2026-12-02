/* Arm ACLE specifies this intrinsic as a same-register NOP bit view. */
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
int main(void) {
  unsigned x[8];
  while (scanf("%u %u %u %u %u %u %u %u", &x[0], &x[1], &x[2], &x[3],
               &x[4], &x[5], &x[6], &x[7]) == 8) {
    uint16_t raw[8], out[8]; int16_t input[8];
    for (unsigned j=0;j<8;j++) raw[j]=(uint16_t)x[j];
    memcpy(input,raw,sizeof input);
    uint16x8_t result=vreinterpretq_u16_s16(vld1q_s16(input));
    vst1q_u16(out,result);
    for (unsigned j=0;j<8;j++) printf("%u ",(unsigned)out[j]);
    puts("");
  }
  return ferror(stdin)?1:0;
}
