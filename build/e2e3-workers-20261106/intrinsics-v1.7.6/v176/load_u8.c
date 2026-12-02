/* All backing bytes are explicitly initialized. Mixed definedness is checked in Coq. */
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>
int main(void) {
  unsigned idx, count, x[24];
  while (scanf("%u %u", &idx, &count)==2) {
    uint8_t input[24], out[8];
    for (unsigned j=0;j<24;j++) {
      if (scanf("%u", &x[j])!=1) return 2;
      input[j]=(uint8_t)x[j];
    }
    if (idx>16 || count>8) return 3;
    vst1_u8(out,vld1_u8(input+idx));
    for (unsigned j=0;j<8;j++) printf("%u ",(unsigned)out[j]);
    puts("");
  }
  return ferror(stdin)?1:0;
}
