#include <stdint.h>
#include <stdio.h>
#include <string.h>
static uint64_t rs = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static const uint32_t SPECIAL[] = {
  0x00000000u, 0x80000000u, 0x3F800000u, 0xBF800000u, 0x40000000u, 0xC0000000u, 0x00000001u, 0x80000001u,
  0x007FFFFFu, 0x807FFFFFu, 0x00800000u, 0x80800000u, 0x7F7FFFFFu, 0xFF7FFFFFu, 0x7F800000u, 0xFF800000u,
  0x7FC00000u, 0xFFC00000u, 0x7FC00001u, 0xFFC12345u, 0x7FFFFFFFu, 0xFFFFFFFFu,
  0x7F800001u, 0xFF800001u, 0x7FA00000u, 0xFFBFFFFFu, 0x7FBFFFFFu, 0xFFA54321u,
  0x3F000000u, 0xBF000000u, 0x41200000u, 0xC1200000u, 0x42C80000u, 0x3DCCCCCDu};
#define NSPECIAL ((int)(sizeof(SPECIAL) / sizeof(SPECIAL[0])))
static uint32_t pick(void) {
  uint64_t r = rnd();
  if ((r & 3) == 0) return (uint32_t)(r >> 8);
  if ((r & 3) == 1) return SPECIAL[(r >> 8) % NSPECIAL];
  if ((r & 3) == 2) { uint32_t b = SPECIAL[(r >> 8) % NSPECIAL]; return b ^ ((uint32_t)((r >> 40) & 1) << 31); }
  return (uint32_t)(0x3F000000u + ((r >> 8) & 0x00FFFFFFu)) | ((uint32_t)((r >> 40) & 1) << 31);
}
