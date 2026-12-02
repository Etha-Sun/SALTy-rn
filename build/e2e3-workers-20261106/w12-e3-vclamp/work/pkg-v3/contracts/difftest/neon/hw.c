/* Hardware side of the NeonModel.v differential test: reads cases ("fn n v1 ... vn"), recomputes them with the REAL
   AArch64 NEON intrinsics (run under qemu-aarch64), prints "fn out1 out2 ...". */
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef long long ll;
typedef unsigned long long ull;
static void pu(uint64_t w) { printf(" %llu", (ull)w); }
static void pbs(const uint8_t *b, int n) { for (int i = 0; i < n; i++) printf(" %d", (int8_t)b[i]); }
static void pbu(const uint8_t *b, int n) { for (int i = 0; i < n; i++) printf(" %d", b[i]); }
static int8x8_t S8(ull w) { return vcreate_s8(w); }
static uint8x8_t U8(ull w) { return vcreate_u8(w); }
static uint64_t RS(int8x8_t v) { return vget_lane_u64(vreinterpret_u64_s8(v), 0); }
static uint64_t RU(uint8x8_t v) { return vget_lane_u64(vreinterpret_u64_u8(v), 0); }

int main(void) {
  char fn[64];
  while (scanf("%63s", fn) == 1) {
    int n;
    ll c[64];
    if (scanf("%d", &n) != 1) return 2;
    for (int i = 0; i < n; i++) if (scanf("%lld", &c[i]) != 1) return 2;
    printf("%s", fn);
    uint8_t b0[16], b1[16], r[16];
    if (!strcmp(fn, "vmax_s8")) pu(RS(vmax_s8(S8(c[0]), S8(c[1]))));
    else if (!strcmp(fn, "vmin_s8")) pu(RS(vmin_s8(S8(c[0]), S8(c[1]))));
    else if (!strcmp(fn, "vmax_u8")) pu(RU(vmax_u8(U8(c[0]), U8(c[1]))));
    else if (!strcmp(fn, "vmin_u8")) pu(RU(vmin_u8(U8(c[0]), U8(c[1]))));
    else if (!strcmp(fn, "vext_s8") || !strcmp(fn, "vext_u8")) {
      /* c[0] = n, c[1], c[2] = the two 64-bit registers */
      int s = !strcmp(fn, "vext_s8");
      uint64_t o = 0;
      switch (c[0]) {
#define E(k) case k: o = s ? RS(vext_s8(S8(c[1]), S8(c[2]), k)) : RU(vext_u8(U8(c[1]), U8(c[2]), k)); break;
        E(0) E(1) E(2) E(3) E(4) E(5) E(6) E(7)
#undef E
        default: return 3;
      }
      pu(o);
    }
    else if (!strcmp(fn, "vld1_s8") || !strcmp(fn, "vld1_u8")) {
      for (int i = 0; i < 8; i++) b0[i] = (uint8_t)c[i];
      if (!strcmp(fn, "vld1_s8")) pu(RS(vld1_s8((const int8_t *)b0))); else pu(RU(vld1_u8(b0)));
    }
    else if (!strcmp(fn, "vget_low_s8") || !strcmp(fn, "vget_low_u8")) {
      for (int i = 0; i < 16; i++) b0[i] = (uint8_t)c[i];
      if (!strcmp(fn, "vget_low_s8")) pu(RS(vget_low_s8(vld1q_s8((const int8_t *)b0)))); else pu(RU(vget_low_u8(vld1q_u8(b0))));
    }
    else if (!strcmp(fn, "vst1_s8") || !strcmp(fn, "vst1_u8")) {
      if (!strcmp(fn, "vst1_s8")) { vst1_s8((int8_t *)r, S8(c[0])); pbs(r, 8); } else { vst1_u8(r, U8(c[0])); pbu(r, 8); }
    }
    else if (!strcmp(fn, "vst1_lane_u32_s") || !strcmp(fn, "vst1_lane_u32_u")) {
      vst1_lane_u32((uint32_t *)r, vreinterpret_u32_s8(S8(c[0])), 0);
      if (!strcmp(fn, "vst1_lane_u32_s")) pbs(r, 4); else pbu(r, 4);
    }
    else if (!strcmp(fn, "vst1_lane_u16_s") || !strcmp(fn, "vst1_lane_u16_u")) {
      vst1_lane_u16((uint16_t *)r, vreinterpret_u16_s8(S8(c[0])), 0);
      if (!strcmp(fn, "vst1_lane_u16_s")) pbs(r, 2); else pbu(r, 2);
    }
    else if (!strcmp(fn, "vst1_lane_s8")) { vst1_lane_s8((int8_t *)r, S8(c[0]), 0); pbs(r, 1); }
    else if (!strcmp(fn, "vst1_lane_u8")) { vst1_lane_u8(r, U8(c[0]), 0); pbu(r, 1); }
    else if (!strcmp(fn, "vmaxq_s8") || !strcmp(fn, "vminq_s8") || !strcmp(fn, "vmaxq_u8") || !strcmp(fn, "vminq_u8")) {
      for (int i = 0; i < 16; i++) { b0[i] = (uint8_t)c[i]; b1[i] = (uint8_t)c[16 + i]; }
      if (!strcmp(fn, "vmaxq_s8")) vst1q_s8((int8_t *)r, vmaxq_s8(vld1q_s8((int8_t *)b0), vld1q_s8((int8_t *)b1)));
      else if (!strcmp(fn, "vminq_s8")) vst1q_s8((int8_t *)r, vminq_s8(vld1q_s8((int8_t *)b0), vld1q_s8((int8_t *)b1)));
      else if (!strcmp(fn, "vmaxq_u8")) vst1q_u8(r, vmaxq_u8(vld1q_u8(b0), vld1q_u8(b1)));
      else vst1q_u8(r, vminq_u8(vld1q_u8(b0), vld1q_u8(b1)));
      if (fn[strlen(fn) - 2] == 's') pbs(r, 16); else pbu(r, 16);
    }
    else if (!strcmp(fn, "vdupq_n_s8")) { vst1q_s8((int8_t *)r, vdupq_n_s8((int8_t)c[0])); pbs(r, 16); }
    else if (!strcmp(fn, "vdupq_n_u8")) { vst1q_u8(r, vdupq_n_u8((uint8_t)c[0])); pbu(r, 16); }
    else if (!strcmp(fn, "vld1q_vst1q_s8")) {
      for (int i = 0; i < 16; i++) b0[i] = (uint8_t)c[i];
      vst1q_s8((int8_t *)r, vld1q_s8((const int8_t *)b0)); pbs(r, 16);
    }
    else if (!strcmp(fn, "vld1q_vst1q_u8")) {
      for (int i = 0; i < 16; i++) b0[i] = (uint8_t)c[i];
      vst1q_u8(r, vld1q_u8(b0)); pbu(r, 16);
    }
    else return 4;
    printf("\n");
  }
  return 0;
}
