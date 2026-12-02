#include <stdio.h>
#include <stdint.h>
#include <hexagon_protos.h>
#include <hexagon_types.h>
#include <hvx_hexagon_protos.h>
int main(void) {
  uint8_t u[128] __attribute__((aligned(128))), v[128] __attribute__((aligned(128))), o[128] __attribute__((aligned(128)));
  for (int i = 0; i < 128; i++) { u[i] = i; v[i] = i + 128; }
  HVX_Vector vu = *(HVX_Vector*)u, vv = *(HVX_Vector*)v;
  *(HVX_Vector*)o = Q6_V_lo_W(Q6_W_vshuff_VVR(vu, vv, -1));
  for (int i = 0; i < 128; i++) printf("%d ", o[i]);
  printf("\n");
  *(HVX_Vector*)o = Q6_V_hi_W(Q6_W_vshuff_VVR(vu, vv, -1));
  for (int i = 0; i < 128; i++) printf("%d ", o[i]);
  printf("\n");
  *(HVX_Vector*)o = Q6_V_vror_VR(vu, 64);
  for (int i = 0; i < 128; i++) printf("%d ", o[i]);
  printf("\n");
  return 0;
}
