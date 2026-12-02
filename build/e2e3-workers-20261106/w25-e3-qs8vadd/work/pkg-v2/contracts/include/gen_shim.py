#!/usr/bin/env python3
"""Generates contracts/include/arm_neon.h: the declaration-only NEON header used when the verbatim kernel is
preprocessed (gcc -E).  Vector types are structs of lanes whose field types are the QCP element types
(the contracts in contracts/neon/qcpo_neon.h are written against the same types).  usage: gen_shim.py > arm_neon.h"""
V = [("int8x8_t", "char", 8), ("int8x16_t", "char", 16), ("int16x4_t", "short", 4), ("int16x8_t", "short", 8),
     ("int32x4_t", "int", 4), ("uint16x4_t", "unsigned short", 4), ("uint32x2_t", "unsigned int", 2)]
h = "#ifndef VEKTO_SHIM_ARM_NEON_H\n#define VEKTO_SHIM_ARM_NEON_H\n#include <stdint.h>\n"
for name, ty, n in V:
    h += "typedef struct %s { %s } %s;\n" % (name, " ".join("%s s%d;" % (ty, i) for i in range(n)), name)
h += """int8x8_t vld1_s8(const int8_t* p);
void vst1_s8(int8_t* p, int8x8_t v);
void vst1q_s8(int8_t* p, int8x16_t v);
void vst1_lane_s8(int8_t* p, int8x8_t v, int lane);
void vst1_lane_u16(void* p, uint16x4_t v, int lane);
void vst1_lane_u32(void* p, uint32x2_t v, int lane);
int8x8_t vdup_n_s8(int8_t v);
int8x16_t vdupq_n_s8(int8_t v);
int16x8_t vdupq_n_s16(int16_t v);
int32x4_t vdupq_n_s32(int32_t v);
int16x8_t vsubl_s8(int8x8_t a, int8x8_t b);
int16x4_t vget_low_s16(int16x8_t a);
int16x4_t vget_high_s16(int16x8_t a);
int8x8_t vget_low_s8(int8x16_t a);
int32x4_t vmovl_s16(int16x4_t a);
int32x4_t vmulq_s32(int32x4_t a, int32x4_t b);
int32x4_t vmlaq_s32(int32x4_t a, int32x4_t b, int32x4_t c);
int32x4_t vrshlq_s32(int32x4_t a, int32x4_t b);
int16x4_t vqmovn_s32(int32x4_t a);
int8x8_t vqmovn_s16(int16x8_t a);
int16x8_t vcombine_s16(int16x4_t a, int16x4_t b);
int8x16_t vcombine_s8(int8x8_t a, int8x8_t b);
int16x8_t vqaddq_s16(int16x8_t a, int16x8_t b);
int8x8_t vmax_s8(int8x8_t a, int8x8_t b);
int8x8_t vmin_s8(int8x8_t a, int8x8_t b);
int8x16_t vmaxq_s8(int8x16_t a, int8x16_t b);
int8x16_t vminq_s8(int8x16_t a, int8x16_t b);
int8x8_t vext_s8(int8x8_t a, int8x8_t b, int n);
uint16x4_t vreinterpret_u16_s8(int8x8_t a);
uint32x2_t vreinterpret_u32_s8(int8x8_t a);
#endif
"""
print(h, end="")
