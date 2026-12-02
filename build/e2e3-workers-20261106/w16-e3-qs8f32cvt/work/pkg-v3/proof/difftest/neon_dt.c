/* Differential test of the NEON intrinsic contracts of contracts/neon against the real instructions (qemu-aarch64 user mode).
   One record per line: TAG followed by decimal integers.  Float values are 32-bit patterns.  Deterministic (fixed PRNG seed). */
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint64_t st = 0xD1B54A32D192ED03ull;
static uint32_t rnd(void) {
  st ^= st << 13; st ^= st >> 7; st ^= st << 17;
  return (uint32_t)(st >> 16);
}

static const uint32_t SPECIAL[] = {
  0x00000000u, 0x80000000u, 0x00000001u, 0x80000001u, 0x007fffffu, 0x807fffffu, 0x00800000u, 0x80800000u,
  0x3f800000u, 0xbf800000u, 0x40000000u, 0x7f7fffffu, 0xff7fffffu, 0x7f800000u, 0xff800000u, 0x7fc00000u,
  0xffc00000u, 0x7f800001u, 0xff800001u, 0x7fffffffu, 0xffffffffu, 0x7fa5a5a5u, 0x3f000000u, 0x4b000000u,
  0x4b800000u, 0xcb000000u, 0x7fffff80u, 0x00000100u, 0x0000ffffu, 0xffff0000u, 0x7fffff00u, 0x80000100u};
#define NSPEC (sizeof(SPECIAL) / sizeof(SPECIAL[0]))

static uint32_t any32(void) {
  uint32_t k = rnd() % 8;
  if (k == 0) return SPECIAL[rnd() % NSPEC];
  if (k == 1) return (uint32_t)((int32_t)(rnd() % 513) - 256);
  if (k == 2) return (uint32_t)((int32_t)(rnd() % 2001) - 1000) * 1000u;
  if (k == 3) return rnd() & 0xff;
  return rnd() ^ (rnd() << 16);
}
/* float operands for the multiplications: mostly finite values over the whole exponent range (any32 yields mostly NaN patterns
   for negative integers), with specials and NaNs mixed in */
static uint32_t anyf(void) {
  uint32_t k = rnd() % 10;
  if (k == 0) return SPECIAL[rnd() % NSPEC];
  if (k == 9) return any32();
  static const uint32_t EX[] = {0, 1, 2, 3, 126, 127, 128, 129, 253, 254};
  uint32_t e = (k == 1 || k == 2) ? EX[rnd() % 10] : rnd() % 255;
  uint32_t m = (rnd() % 4 == 0) ? (rnd() % 2 ? 0 : 0x7fffff) : (rnd() & 0x7fffff);
  return ((rnd() & 1) << 31) | (e << 23) | m;
}

static int16_t any16(void) {
  uint32_t k = rnd() % 6;
  if (k == 0) return (int16_t)(rnd() % 2 ? 32767 : -32768);
  if (k == 1) return (int16_t)((int32_t)(rnd() % 257) - 128);
  if (k == 2) return (int16_t)((int32_t)(rnd() % 65281) - 32640);
  return (int16_t)rnd();
}
static int8_t any8(void) { return (int8_t)(rnd() % 4 == 0 ? (rnd() % 2 ? 127 : -128) : rnd()); }

static void pu(uint32_t x) { printf(" %u", x); }
static void pd(int32_t x) { printf(" %d", x); }
static void nl(void) { printf("\n"); }

int main(void) {
  const int N = 6000;
  for (int c = 0; c < N; c++) {
    /* VDUP16 (-32768 <= v <= 32767 by contract) */
    int16_t v = any16();
    int16x8_t r = vdupq_n_s16(v);
    int16_t o[8];
    vst1q_s16(o, r);
    printf("VDUP16"); pd(v); for (int j = 0; j < 8; j++) pd(o[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    uint32_t w = any32();
    float f; memcpy(&f, &w, 4);
    float32x4_t r = vdupq_n_f32(f);
    uint32_t o[4];
    vst1q_u32(o, vreinterpretq_u32_f32(r));
    printf("VDUPF"); pu(w); for (int j = 0; j < 4; j++) pu(o[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    int8_t T[24];
    for (int j = 0; j < 24; j++) T[j] = any8();
    int i = (int)(rnd() % 17);
    int8x8_t r = vld1_s8(T + i);
    int8_t o[8];
    vst1_s8(o, r);
    printf("VLD1"); pu(i); for (int j = 0; j < 24; j++) pd(T[j]); for (int j = 0; j < 8; j++) pd(o[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    int16_t a[8];
    for (int j = 0; j < 8; j++) a[j] = any16();
    int16x8_t va = vld1q_s16(a);
    int16_t lo[4], hi[4];
    vst1_s16(lo, vget_low_s16(va));
    vst1_s16(hi, vget_high_s16(va));
    printf("GETLO16"); for (int j = 0; j < 8; j++) pd(a[j]); for (int j = 0; j < 4; j++) pd(lo[j]); nl();
    printf("GETHI16"); for (int j = 0; j < 8; j++) pd(a[j]); for (int j = 0; j < 4; j++) pd(hi[j]); nl();
    int32_t m[4];
    vst1q_s32(m, vmovl_s16(vget_low_s16(va)));
    printf("MOVL"); for (int j = 0; j < 4; j++) pd(a[j]); for (int j = 0; j < 4; j++) pd(m[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    /* VADDW: a (int16 x8) + sign-extended b (int8 x8), wrapping in 16 bits */
    int16_t a[8]; int8_t b[8];
    for (int j = 0; j < 8; j++) { a[j] = any16(); b[j] = any8(); }
    int16_t o[8];
    vst1q_s16(o, vaddw_s8(vld1q_s16(a), vld1_s8(b)));
    printf("ADDW"); for (int j = 0; j < 8; j++) pd(a[j]); for (int j = 0; j < 8; j++) pd(b[j]); for (int j = 0; j < 8; j++) pd(o[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    int32_t a[4];
    for (int j = 0; j < 4; j++) a[j] = (int32_t)any32();
    uint32_t o[4];
    vst1q_u32(o, vreinterpretq_u32_f32(vcvtq_f32_s32(vld1q_s32(a))));
    printf("CVTF"); for (int j = 0; j < 4; j++) pd(a[j]); for (int j = 0; j < 4; j++) pu(o[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    uint32_t a[4], b[4];
    for (int j = 0; j < 4; j++) { a[j] = anyf(); b[j] = anyf(); }
    uint32_t o[4];
    vst1q_u32(o, vreinterpretq_u32_f32(vmulq_f32(vreinterpretq_f32_u32(vld1q_u32(a)), vreinterpretq_f32_u32(vld1q_u32(b)))));
    printf("MULF"); for (int j = 0; j < 4; j++) pu(a[j]); for (int j = 0; j < 4; j++) pu(b[j]); for (int j = 0; j < 4; j++) pu(o[j]); nl();
  }
  for (int c = 0; c < N; c++) {
    uint32_t a[4];
    for (int j = 0; j < 4; j++) a[j] = any32();
    float32x4_t va = vreinterpretq_f32_u32(vld1q_u32(a));
    uint32_t lo[2], hi[2];
    vst1_u32(lo, vreinterpret_u32_f32(vget_low_f32(va)));
    vst1_u32(hi, vreinterpret_u32_f32(vget_high_f32(va)));
    printf("GETLOF"); for (int j = 0; j < 4; j++) pu(a[j]); for (int j = 0; j < 2; j++) pu(lo[j]); nl();
    printf("GETHIF"); for (int j = 0; j < 4; j++) pu(a[j]); for (int j = 0; j < 2; j++) pu(hi[j]); nl();
    /* stores into a 6-word buffer with markers: vst1q_f32 (4 words), vst1_f32 (2 words), vst1_lane_f32 (1 word) */
    uint32_t m[6] = {0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu};
    vst1q_f32((float *)m, va);
    printf("ST4"); for (int j = 0; j < 4; j++) pu(a[j]); for (int j = 0; j < 6; j++) pu(m[j]); nl();
    uint32_t m2[6] = {0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu};
    vst1_f32((float *)m2, vget_low_f32(va));
    printf("ST2"); for (int j = 0; j < 4; j++) pu(a[j]); for (int j = 0; j < 6; j++) pu(m2[j]); nl();
    uint32_t m10[6] = {0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu};
    uint32_t m11[6] = {0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu, 0xDEADBEEFu};
    vst1_lane_f32((float *)m10, vget_low_f32(va), 0);
    vst1_lane_f32((float *)m11, vget_low_f32(va), 1);
    printf("ST1L"); for (int j = 0; j < 4; j++) pu(a[j]); pu(m10[0]); pu(m10[1]); pu(m11[0]); pu(m11[1]); nl();
  }
  return 0;
}
