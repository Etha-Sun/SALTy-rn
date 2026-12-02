/* Differential test of contracts/neon/NeonLanes.v against the real AArch64 instructions (qemu-aarch64).
   Environment: FPCR.RMode = RN, FZ = 0, DN = 0 (QEMU user-mode default).
   Each line: TAG numbers... (decimal; 64-bit register values as unsigned decimals).
   The kernel translation unit is included so that its static load_tail_reduce_minmax_f32 is the original code. */
#include <arm_neon.h>
#include <stddef.h>
#include "pool.h"
#include KERNEL_SOURCE

static uint32_t b_of(float f) { uint32_t b; memcpy(&b, &f, 4); return b; }
static uint64_t pk(uint32_t lo, uint32_t hi) { return (uint64_t)lo | ((uint64_t)hi << 32); }
static float32x2_t v2_of(uint64_t w) { uint32_t t[2] = {(uint32_t)w, (uint32_t)(w >> 32)}; return vreinterpret_f32_u32(vld1_u32(t)); }
static uint64_t w_of(float32x2_t v) { uint32_t t[2]; vst1_u32(t, vreinterpret_u32_f32(v)); return pk(t[0], t[1]); }
static float32x4_t v4_of(const uint32_t* a) { return vreinterpretq_f32_u32(vld1q_u32(a)); }
static void st4(float32x4_t v, uint32_t* o) { vst1q_u32(o, vreinterpretq_u32_f32(v)); }
#define U(x) ((unsigned long long)(x))

int main(void) {
  uint32_t a[4], b[4], o[4], A[8];
  for (int it = 0; it < 6000; it++) {
    for (int k = 0; k < 4; k++) { a[k] = pick(); b[k] = pick(); }
    st4(vmaxq_f32(v4_of(a), v4_of(b)), o);
    printf("FMAXQ %u %u %u %u %u %u %u %u %u %u %u %u\n", a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3], o[0], o[1], o[2], o[3]);
  }
  for (int it = 0; it < 4000; it++) {
    uint64_t x = pk(pick(), pick()), y = pk(pick(), pick());
    printf("FMAX2 %llu %llu %llu\n", U(x), U(y), U(w_of(vmax_f32(v2_of(x), v2_of(y)))));
    printf("VPMAX %llu %llu %llu\n", U(x), U(y), U(w_of(vpmax_f32(v2_of(x), v2_of(y)))));
    printf("GLANE %llu %u\n", U(x), b_of(vget_lane_f32(v2_of(x), 0)));
  }
  for (int it = 0; it < 2000; it++) {
    for (int k = 0; k < 4; k++) a[k] = pick();
    float32x4_t v = v4_of(a);
    printf("GLOW %u %u %u %u %llu\n", a[0], a[1], a[2], a[3], U(w_of(vget_low_f32(v))));
    printf("GHIGH %u %u %u %u %llu\n", a[0], a[1], a[2], a[3], U(w_of(vget_high_f32(v))));
  }
  for (int it = 0; it < 2000; it++) {
    for (int k = 0; k < 8; k++) A[k] = pick();
    int idx = (int)(rnd() % 5);
    const float* p = (const float*)A + idx;
    printf("LD2 %d", idx); for (int k = 0; k < 8; k++) printf(" %u", A[k]);
    printf(" %llu\n", U(w_of(vld1_f32(p))));
    printf("LD2DUP %d", idx); for (int k = 0; k < 8; k++) printf(" %u", A[k]);
    printf(" %llu\n", U(w_of(vld1_dup_f32(p))));
    int idq = (int)(rnd() % 5);
    st4(vld1q_f32((const float*)A + idq), o);
    printf("LDQ %d", idq); for (int k = 0; k < 8; k++) printf(" %u", A[k]);
    printf(" %u %u %u %u\n", o[0], o[1], o[2], o[3]);
    st4(vld1q_dup_f32((const float*)A + idq), o);
    printf("LDQDUP %d", idq); for (int k = 0; k < 8; k++) printf(" %u", A[k]);
    printf(" %u %u %u %u\n", o[0], o[1], o[2], o[3]);
  }
  for (int it = 0; it < 6000; it++) {
    for (int k = 0; k < 4; k++) a[k] = pick();
    for (int k = 0; k < 8; k++) A[k] = pick();
    int cnt = (int)(rnd() % 4), pos = (int)(rnd() % 5);
    float mx = 0;
    load_tail_reduce_minmax_f32(&mx, v4_of(a), (const float*)A + pos, (size_t)cnt);
    printf("TAIL %u %u %u %u %d %d", a[0], a[1], a[2], a[3], pos, cnt);
    for (int k = 0; k < 8; k++) printf(" %u", A[k]);
    printf(" %u\n", b_of(mx));
  }
  return 0;
}
