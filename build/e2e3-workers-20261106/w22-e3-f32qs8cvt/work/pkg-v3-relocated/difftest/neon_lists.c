/* Differential test of the list-level (whole-register) NEON contract functions of proof/bridge/lanes/NeonLists.v against the
 * real AArch64 instructions, run under qemu-aarch64.  One line per case: "<op> <param> <inputs...> <outputs...>" (decimal;
 * float vectors are printed as the bit patterns of their lanes).  Pools come from a fixed xorshift (reproducible). */
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint64_t rs = 0x9E3779B97F4A7C15ull;
static uint32_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (uint32_t)(rs >> 16); }

static const uint32_t SPEC[] = {
  0x00000000, 0x80000000, 0x00000001, 0x007fffff, 0x00800000, 0x3f800000, 0xbf800000, 0x3f000000, 0xbf000000, 0x3fc00000,
  0x42fe0000, 0xc3000000, 0x42ff0000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000, 0x7f800001,
  0x7fffffff, 0x4effffff, 0xcf000000, 0x4f000000, 0x47000000, 0x4b000000, 0x4b800000, 0x477fff00, 0xc7000000, 0x47000100,
  0x3effffff, 0x40a00000, 0xc0200000, 0x4f800000, 0xcf800000, 0x38000000};
#define NSPEC (sizeof(SPEC) / sizeof(SPEC[0]))
static uint32_t rf(void) { return (rnd() % 3 == 0) ? SPEC[rnd() % NSPEC] : rnd(); }
static int32_t rs32(void) {
  switch (rnd() % 6) {
    case 0: return (int32_t)(rnd() % 65536) - 32768;
    case 1: return (int32_t)(rnd() % 600) - 300;
    case 2: return (int32_t)(rnd() % 3) - 1 + ((rnd() & 1) ? 32768 : -32768);
    case 3: return (int32_t)(rnd() % 3) - 1 + ((rnd() & 1) ? 2147483647 : (-2147483647 - 1));
    case 4: return (int32_t)(rnd() % 3) - 1 + ((rnd() & 1) ? 127 : -128);
    default: return (int32_t)rnd();
  }
}
static int16_t rs16(void) {
  switch (rnd() % 5) {
    case 0: return (int16_t)(rnd() % 600) - 300;
    case 1: return (int16_t)(rnd() % 3) - 1 + ((rnd() & 1) ? 32767 : -32768);
    case 2: return (int16_t)(rnd() % 3) - 1 + ((rnd() & 1) ? 127 : -128);
    default: return (int16_t)rnd();
  }
}
static int8_t rs8(void) { return (int8_t)((rnd() % 4 == 0) ? ((rnd() & 1) ? 127 : -128) : rnd()); }

#define NC 300

int main(void) {
  for (int c = 0; c < NC; c++) {
    /* vld1q_f32: 8 source words (the contract needs >= 4 readable), result = lanes 0..3 */
    uint32_t src[8];
    for (int i = 0; i < 8; i++) src[i] = rf();
    uint32_t o4[4];
    vst1q_u32(o4, vreinterpretq_u32_f32(vld1q_f32((const float *)src)));
    printf("vld1q_f32 0");
    for (int i = 0; i < 8; i++) printf(" %u", src[i]);
    for (int i = 0; i < 4; i++) printf(" %u", o4[i]);
    printf("\n");

    uint32_t fx[4], fy[4];
    for (int i = 0; i < 4; i++) { fx[i] = rf(); fy[i] = rf(); }
    float32x4_t X = vreinterpretq_f32_u32(vld1q_u32(fx)), Y = vreinterpretq_f32_u32(vld1q_u32(fy));
    vst1q_u32(o4, vreinterpretq_u32_f32(vmulq_f32(X, Y)));
    printf("vmulq_f32 0");
    for (int i = 0; i < 4; i++) printf(" %u", fx[i]);
    for (int i = 0; i < 4; i++) printf(" %u", fy[i]);
    for (int i = 0; i < 4; i++) printf(" %u", o4[i]);
    printf("\n");

    int32_t ci[4];
    vst1q_s32(ci, vcvtnq_s32_f32(X));
    printf("vcvtnq_s32_f32 0");
    for (int i = 0; i < 4; i++) printf(" %u", fx[i]);
    for (int i = 0; i < 4; i++) printf(" %d", ci[i]);
    printf("\n");

    uint32_t dbits = rf();
    float df;
    memcpy(&df, &dbits, 4);
    vst1q_u32(o4, vreinterpretq_u32_f32(vdupq_n_f32(df)));
    printf("vdupq_n_f32 %u %u %u %u %u\n", dbits, o4[0], o4[1], o4[2], o4[3]);

    int16_t d16 = rs16(), o8[8];
    vst1q_s16(o8, vdupq_n_s16(d16));
    printf("vdupq_n_s16 %d", d16);
    for (int i = 0; i < 8; i++) printf(" %d", o8[i]);
    printf("\n");

    int32_t i4[4];
    int16_t q4[4];
    for (int i = 0; i < 4; i++) i4[i] = rs32();
    vst1_s16(q4, vqmovn_s32(vld1q_s32(i4)));
    printf("vqmovn_s32 0");
    for (int i = 0; i < 4; i++) printf(" %d", i4[i]);
    for (int i = 0; i < 4; i++) printf(" %d", q4[i]);
    printf("\n");

    int16_t a8[8], b8[8], r8[8];
    for (int i = 0; i < 8; i++) { a8[i] = rs16(); b8[i] = rs16(); }
    vst1q_s16(r8, vqaddq_s16(vld1q_s16(a8), vld1q_s16(b8)));
    printf("vqaddq_s16 0");
    for (int i = 0; i < 8; i++) printf(" %d", a8[i]);
    for (int i = 0; i < 8; i++) printf(" %d", b8[i]);
    for (int i = 0; i < 8; i++) printf(" %d", r8[i]);
    printf("\n");

    int16_t ha[4], hb[4];
    for (int i = 0; i < 4; i++) { ha[i] = rs16(); hb[i] = rs16(); }
    vst1q_s16(r8, vcombine_s16(vld1_s16(ha), vld1_s16(hb)));
    printf("vcombine_s16 0");
    for (int i = 0; i < 4; i++) printf(" %d", ha[i]);
    for (int i = 0; i < 4; i++) printf(" %d", hb[i]);
    for (int i = 0; i < 8; i++) printf(" %d", r8[i]);
    printf("\n");

    int8_t qb[8];
    vst1_s8(qb, vqmovn_s16(vld1q_s16(a8)));
    printf("vqmovn_s16 0");
    for (int i = 0; i < 8; i++) printf(" %d", a8[i]);
    for (int i = 0; i < 8; i++) printf(" %d", qb[i]);
    printf("\n");

    int8_t ba[8], bb[8], r16[16];
    for (int i = 0; i < 8; i++) { ba[i] = rs8(); bb[i] = rs8(); }
    vst1q_s8(r16, vcombine_s8(vld1_s8(ba), vld1_s8(bb)));
    printf("vcombine_s8 0");
    for (int i = 0; i < 8; i++) printf(" %d", ba[i]);
    for (int i = 0; i < 8; i++) printf(" %d", bb[i]);
    for (int i = 0; i < 16; i++) printf(" %d", r16[i]);
    printf("\n");

    int8_t e8[8];
#define EXT(N) \
  vst1_s8(e8, vext_s8(vld1_s8(ba), vld1_s8(bb), N)); \
  printf("vext_s8 %d", N); \
  for (int i = 0; i < 8; i++) printf(" %d", ba[i]); \
  for (int i = 0; i < 8; i++) printf(" %d", bb[i]); \
  for (int i = 0; i < 8; i++) printf(" %d", e8[i]); \
  printf("\n");
    EXT(0) EXT(1) EXT(2) EXT(3) EXT(4) EXT(5) EXT(6) EXT(7)

    uint32_t u2[2];
    uint16_t u4[4];
    vst1_u32(u2, vreinterpret_u32_s8(vld1_s8(ba)));
    printf("vreinterpret_u32_s8 0");
    for (int i = 0; i < 8; i++) printf(" %d", ba[i]);
    for (int i = 0; i < 2; i++) printf(" %u", u2[i]);
    printf("\n");
    vst1_u16(u4, vreinterpret_u16_s8(vld1_s8(ba)));
    printf("vreinterpret_u16_s8 0");
    for (int i = 0; i < 8; i++) printf(" %d", ba[i]);
    for (int i = 0; i < 4; i++) printf(" %u", u4[i]);
    printf("\n");

    /* stores: the destination is a 16-byte buffer pre-filled with a sentinel; only the written prefix is reported */
    int8_t buf[16];
    memset(buf, 0x55, 16);
    vst1q_s8(buf, vld1q_s8(r16));
    printf("vst1q_s8 0");
    for (int i = 0; i < 16; i++) printf(" %d", r16[i]);
    for (int i = 0; i < 16; i++) printf(" %d", buf[i]);
    printf("\n");
    memset(buf, 0x55, 16);
    vst1_s8(buf, vld1_s8(ba));
    printf("vst1_s8 0");
    for (int i = 0; i < 8; i++) printf(" %d", ba[i]);
    for (int i = 0; i < 16; i++) printf(" %d", buf[i]);
    printf("\n");
#define STS8(L) \
  memset(buf, 0x55, 16); \
  vst1_lane_s8(buf, vld1_s8(ba), L); \
  printf("vst1_lane_s8 %d", L); \
  for (int i = 0; i < 8; i++) printf(" %d", ba[i]); \
  for (int i = 0; i < 16; i++) printf(" %d", buf[i]); \
  printf("\n");
    STS8(0) STS8(1) STS8(2) STS8(3) STS8(4) STS8(5) STS8(6) STS8(7)
#define STS16(L) \
  memset(buf, 0x55, 16); \
  vst1_lane_u16((uint16_t *)buf, vreinterpret_u16_s8(vld1_s8(ba)), L); \
  printf("vst1_lane_u16 %d", L); \
  for (int i = 0; i < 8; i++) printf(" %d", ba[i]); \
  for (int i = 0; i < 16; i++) printf(" %d", buf[i]); \
  printf("\n");
    STS16(0) STS16(1) STS16(2) STS16(3)
#define STS32(L) \
  memset(buf, 0x55, 16); \
  vst1_lane_u32((uint32_t *)buf, vreinterpret_u32_s8(vld1_s8(ba)), L); \
  printf("vst1_lane_u32 %d", L); \
  for (int i = 0; i < 8; i++) printf(" %d", ba[i]); \
  for (int i = 0; i < 16; i++) printf(" %d", buf[i]); \
  printf("\n");
    STS32(0) STS32(1)
  }
  return 0;
}
