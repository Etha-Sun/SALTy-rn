/* Differential test of the NEON intrinsics of the shared contract library (lib/contracts/neon/decls.h) against the named Coq
 * functions (zmax, zmin, lane8s, lane8u, pack8, Znth), for BOTH s8 and u8:
 *   vdupq_n, vld1q (random offsets), vmaxq, vminq, vget_low / vget_high (the contract qcp_vget_low_* = pack8(a0..a7) /
 *   pack8(a8..a15)), vpmax, vpmin, vget_lane(.,0).
 * Runs on AArch64 (qemu-aarch64-static).  Output: one record per line, "<KIND>_<s8|u8> <ints...>".
 * An int8x8_t / uint8x8_t value is reported as the unsigned 64-bit word of its bytes (lane k = byte k, little endian). */
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>

static uint64_t state = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state; }
/* edge bytes: as int8: 0 1 2 126 127 -128 -127 -2 -1 ; as uint8: 0 1 2 126 127 128 129 254 255 */
static const uint8_t EDGE[9] = {0, 1, 2, 126, 127, 128, 129, 254, 255};
static uint8_t rb(void) {
  uint64_t r = rnd();
  return (r & 3) == 0 ? EDGE[(r >> 8) % 9] : (uint8_t)(r >> 16);
}
static uint64_t r64(void) {
  uint64_t w = 0;
  for (int i = 0; i < 8; i++) w |= (uint64_t)rb() << (8 * i);
  return w;
}
static void pv(const void *p, int n, int sgn) {
  const uint8_t *q = (const uint8_t *)p;
  for (int i = 0; i < n; i++) {
    if (sgn) printf(" %d", (int)(int8_t)q[i]);
    else printf(" %u", (unsigned)q[i]);
  }
}
#define U64(v8, S) vget_lane_u64(vreinterpret_u64_##S(v8), 0)
#define W(x) ((unsigned long long)(x))

/* S: s8|u8, T: element type, VQ/V8: 128-/64-bit vector types, SGN: 1 for signed */
#define SUITE(S, T, VQ, V8, SGN)                                                                                         \
  static void suite_##S(void) {                                                                                         \
    T a[16], b[16], o[16], L[48];                                                                                        \
    for (int n = 0; n < 4000; n++) {                                                                                     \
      for (int i = 0; i < 16; i++) {                                                                                     \
        if (n < 81) { a[i] = (T)EDGE[(n % 9 + i) % 9]; b[i] = (T)EDGE[(n / 9 + 4 * i) % 9]; }                            \
        else { a[i] = (T)rb(); b[i] = (rnd() & 7) == 0 ? a[i] : (T)rb(); }                                               \
      }                                                                                                                  \
      VQ va = vld1q_##S(a), vb = vld1q_##S(b);                                                                           \
      vst1q_##S(o, vmaxq_##S(va, vb));                                                                                   \
      printf("VMAX_" #S); pv(a, 16, SGN); pv(b, 16, SGN); pv(o, 16, SGN); printf("\n");                                  \
      vst1q_##S(o, vminq_##S(va, vb));                                                                                   \
      printf("VMIN_" #S); pv(a, 16, SGN); pv(b, 16, SGN); pv(o, 16, SGN); printf("\n");                                  \
    }                                                                                                                    \
    for (int n = 0; n < 300; n++) {                                                                                      \
      T v = n < 9 ? (T)EDGE[n] : (T)rb();                                                                                \
      vst1q_##S(o, vdupq_n_##S(v));                                                                                      \
      printf("DUP_" #S); pv(&v, 1, SGN); pv(o, 16, SGN); printf("\n");                                                   \
    }                                                                                                                    \
    for (int n = 0; n < 600; n++) {                                                                                      \
      for (int i = 0; i < 48; i++) L[i] = (T)rb();                                                                       \
      int idx = n == 0 ? 0 : n == 1 ? 32 : (int)(rnd() % 33);                                                            \
      vst1q_##S(o, vld1q_##S(L + idx));                                                                                  \
      printf("LD_" #S " %d", idx); pv(L, 48, SGN); pv(o, 16, SGN); printf("\n");                                         \
    }                                                                                                                    \
    for (int n = 0; n < 2000; n++) {                                                                                     \
      for (int i = 0; i < 16; i++) a[i] = n < 9 ? (T)EDGE[(n + i) % 9] : (T)rb();                                        \
      VQ v = vld1q_##S(a);                                                                                               \
      printf("GLOW_" #S); pv(a, 16, SGN); printf(" %llu\n", W(U64(vget_low_##S(v), S)));                                 \
      printf("GHIGH_" #S); pv(a, 16, SGN); printf(" %llu\n", W(U64(vget_high_##S(v), S)));                               \
    }                                                                                                                    \
    for (int n = 0; n < 3000; n++) {                                                                                     \
      uint64_t wa = r64(), wb = r64();                                                                                   \
      if (n < 9) { wa = 0; wb = 0; for (int k = 0; k < 8; k++) { wa |= (uint64_t)EDGE[(n + k) % 9] << (8 * k); wb |= (uint64_t)EDGE[(2 * n + 3 * k) % 9] << (8 * k); } } \
      V8 xa = vcreate_##S(wa), xb = vcreate_##S(wb);                                                                     \
      printf("VPMAX_" #S " %llu %llu %llu\n", W(wa), W(wb), W(U64(vpmax_##S(xa, xb), S)));                               \
      printf("VPMIN_" #S " %llu %llu %llu\n", W(wa), W(wb), W(U64(vpmin_##S(xa, xb), S)));                               \
    }                                                                                                                    \
    for (int n = 0; n < 1000; n++) {                                                                                     \
      uint64_t w = n < 9 ? (uint64_t)EDGE[n] | (r64() << 8) : r64();                                                     \
      T r = vget_lane_##S(vcreate_##S(w), 0);                                                                            \
      printf("GL_" #S " %llu", W(w)); pv(&r, 1, SGN); printf("\n");                                                      \
    }                                                                                                                    \
  }

SUITE(s8, int8_t, int8x16_t, int8x8_t, 1)
SUITE(u8, uint8_t, uint8x16_t, uint8x8_t, 0)

int main(void) {
  suite_s8();
  suite_u8();
  return 0;
}
