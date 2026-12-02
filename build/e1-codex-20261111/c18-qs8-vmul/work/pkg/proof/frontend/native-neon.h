/* Declaration-only frontend; no intrinsic contracts are defined here. */
#include "/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/intrinsics-v1.6/neon/neon_types.h"
float32x4_t vaddq_f32(float32x4_t a0, float32x4_t a1);
int16x8_t vcombine_s16(int16x4_t a0, int16x4_t a1);
float32x4_t vcvtq_f32_s32(int32x4_t a0);
int8x8_t vdup_n_s8(int8_t a0);
float32x4_t vdupq_n_f32(float a0);
int32x4_t vdupq_n_s32(int32_t a0);
int8x8_t vext_s8(int8x8_t a0, int8x8_t a1, int a2);
int16x4_t vget_high_s16(int16x8_t a0);
int16x4_t vget_low_s16(int16x8_t a0);
int8x8_t vld1_s8(const int8_t *p);
int8x8_t vmax_s8(int8x8_t a0, int8x8_t a1);
int8x8_t vmin_s8(int8x8_t a0, int8x8_t a1);
int32x4_t vmull_s16(int16x4_t a0, int16x4_t a1);
float32x4_t vmulq_f32(float32x4_t a0, float32x4_t a1);
int16x8_t vqmovn_high_s32(int16x4_t a0, int32x4_t a1);
int8x8_t vqmovn_s16(int16x8_t a0);
int16x4_t vqmovn_s32(int32x4_t a0);
int32x4_t vqsubq_s32(int32x4_t a0, int32x4_t a1);
uint16x4_t vreinterpret_u16_s8(int8x8_t a0);
uint32x2_t vreinterpret_u32_s8(int8x8_t a0);
int32x4_t vreinterpretq_s32_f32(float32x4_t a0);
void vst1_lane_s8(int8_t *p, int8x8_t a, int imm);
void vst1_lane_u16(void *p, uint16x4_t a, int imm);
void vst1_lane_u32(void *p, uint32x2_t a, int imm);
void vst1_s8(int8_t *p, int8x8_t a);
int16x8_t vsubl_s8(int8x8_t a0, int8x8_t a1);
