/* Differential test of the NEON intrinsics used by xnn_s8_rmax_ukernel__neon_u32_acc2 against the named Coq functions of the
 * shared intrinsic contract library (zmax, lane8, pack8, Znth). Runs on AArch64 (qemu-aarch64-static). Output: one record per line. */
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>

static uint64_t state = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state; }
static int8_t r8(void) {
  static const int8_t edge[] = {-128, -127, -2, -1, 0, 1, 2, 126, 127};
  uint64_t r = rnd();
  return (r & 3) == 0 ? edge[(r >> 8) % 9] : (int8_t)(r >> 16);
}
static uint64_t r64(void) {
  uint64_t w = 0;
  for (int i = 0; i < 8; i++) w |= (uint64_t)(uint8_t)r8() << (8 * i);
  return w;
}
static void pv(const int8_t *p, int n) { for (int i = 0; i < n; i++) printf(" %d", p[i]); }
static uint64_t u64_of(int8x8_t v) { return vget_lane_u64(vreinterpret_u64_s8(v), 0); }

int main(void) {
  int8_t a[16], b[16], o[16], L[48];
  for (int n = 0; n < 4000; n++) {
    for (int i = 0; i < 16; i++) { a[i] = r8(); b[i] = r8(); }
    vst1q_s8(o, vmaxq_s8(vld1q_s8(a), vld1q_s8(b)));
    printf("VMAX"); pv(a, 16); pv(b, 16); pv(o, 16); printf("\n");
  }
  for (int n = 0; n < 300; n++) {
    int8_t v = r8();
    vst1q_s8(o, vdupq_n_s8(v));
    printf("DUP %d", v); pv(o, 16); printf("\n");
  }
  for (int n = 0; n < 600; n++) {
    for (int i = 0; i < 48; i++) L[i] = r8();
    int idx = (int)(rnd() % 33);
    vst1q_s8(o, vld1q_s8(L + idx));
    printf("LD %d", idx); pv(L, 48); pv(o, 16); printf("\n");
  }
  for (int n = 0; n < 2000; n++) {
    for (int i = 0; i < 16; i++) a[i] = r8();
    int8x16_t v = vld1q_s8(a);
    printf("GLOW"); pv(a, 16); printf(" %llu\n", (unsigned long long)u64_of(vget_low_s8(v)));
    printf("GHIGH"); pv(a, 16); printf(" %llu\n", (unsigned long long)u64_of(vget_high_s8(v)));
  }
  for (int n = 0; n < 3000; n++) {
    uint64_t wa = r64(), wb = r64();
    uint64_t w = u64_of(vpmax_s8(vcreate_s8(wa), vcreate_s8(wb)));
    printf("VPM %llu %llu %llu\n", (unsigned long long)wa, (unsigned long long)wb, (unsigned long long)w);
  }
  for (int n = 0; n < 1000; n++) {
    uint64_t w = r64();
    int r = vget_lane_s8(vcreate_s8(w), 0);
    printf("GL %llu %d\n", (unsigned long long)w, r);
  }
  return 0;
}
