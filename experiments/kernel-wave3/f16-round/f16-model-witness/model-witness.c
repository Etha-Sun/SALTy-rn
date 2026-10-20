/* Diagnostic of the frozen fabsf abstraction, not a kernel counterexample.
   The abstract return is supplied explicitly; this does not call real fabsf. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
static uint32_t bits(float x) { uint32_t u; memcpy(&u,&x,4); return u; }
static float from_bits(uint32_t u) { float x; memcpy(&x,&u,4); return x; }
static uint16_t finish(uint32_t input_bits, uint32_t abstract_abs_bits) {
  float ax=from_bits(abstract_abs_bits);
  uint32_t vbias=(abstract_abs_bits+UINT32_C(0x07800000)) & UINT32_C(0x7F800000);
  if (vbias<UINT32_C(0x40000000)) vbias=UINT32_C(0x40000000);
  float vscale=ax*5.192296858534828e33f;
  float vr=vscale*7.7037197775489436e-34f+from_bits(vbias);
  uint32_t ur=bits(vr);
  uint16_t h=(uint16_t)((ur & UINT32_C(0x0FFF))+((ur>>13)&UINT32_C(0x7C00)));
  if (abstract_abs_bits>UINT32_C(0x7F800000)) h=UINT16_C(0x7E00);
  return (uint16_t)(((input_bits>>16)&UINT32_C(0x8000))|h);
}
int main(void) {
  uint16_t a=finish(0,0), b=finish(0,UINT32_C(0x80000000));
  printf("input=+0 abstract_abs=+0 output=0x%04x\n",a);
  printf("input=+0 abstract_abs=-0 output=0x%04x\n",b);
  return !(a==0 && b==UINT16_C(0x7e00));
}
