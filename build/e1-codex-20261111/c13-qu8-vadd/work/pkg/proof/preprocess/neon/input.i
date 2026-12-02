typedef signed char int8_t; typedef unsigned char uint8_t; typedef short int16_t; typedef unsigned short uint16_t;
typedef int int32_t; typedef unsigned int uint32_t; typedef unsigned long long size_t;
typedef struct float32x4_t { unsigned int s[4]; } float32x4_t;
typedef struct float32x2_t { unsigned int s[2]; } float32x2_t;
typedef struct int32x4_t { unsigned int s[4]; } int32x4_t;
typedef struct uint32x4_t { unsigned int s[4]; } uint32x4_t;
typedef struct int32x2_t { unsigned int s[2]; } int32x2_t;
typedef struct uint16x8_t { unsigned short s[8]; } uint16x8_t;
typedef struct uint32x2x2_t { unsigned int s[4]; } uint32x2x2_t;
typedef struct uint32x2_t { unsigned int s[2]; } uint32x2_t;
typedef struct int16x8_t { unsigned short s[8]; } int16x8_t;
typedef struct int16x4_t { unsigned short s[4]; } int16x4_t;
typedef struct uint16x4_t { unsigned short s[4]; } uint16x4_t;
typedef struct int8x16_t { unsigned char s[16]; } int8x16_t;
typedef struct uint8x16_t { unsigned char s[16]; } uint8x16_t;
typedef struct int8x8_t { unsigned char s[8]; } int8x8_t;
typedef struct uint8x8_t { unsigned char s[8]; } uint8x8_t;
typedef struct uint8x16x4_t { unsigned char s[64]; } uint8x16x4_t;
struct xnn_qu8_add_minmax_params {
  struct {
    uint8_t a_zero_point;
    uint8_t b_zero_point;
    int32_t bias;
    int32_t a_multiplier;
    int32_t b_multiplier;
    int32_t shift;
    int16_t output_zero_point;
    uint8_t output_min;
    uint8_t output_max;
  } scalar;
};
int16x8_t vcombine_s16(int16x4_t a0, int16x4_t a1);
uint8x8_t vdup_n_u8(uint8_t a0);
int16x8_t vdupq_n_s16(int16_t a0);
int32x4_t vdupq_n_s32(int32_t a0);
uint8x8_t vext_u8(uint8x8_t a0, uint8x8_t a1, int a2);
int16x4_t vget_high_s16(int16x8_t a0);
int16x4_t vget_low_s16(int16x8_t a0);
uint8x8_t vld1_u8(const uint8_t *p);
uint8x8_t vmax_u8(uint8x8_t a0, uint8x8_t a1);
uint8x8_t vmin_u8(uint8x8_t a0, uint8x8_t a1);
int32x4_t vmlaq_s32(int32x4_t a0, int32x4_t a1, int32x4_t a2);
int32x4_t vmovl_s16(int16x4_t a0);
int32x4_t vmulq_s32(int32x4_t a0, int32x4_t a1);
int16x8_t vqaddq_s16(int16x8_t a0, int16x8_t a1);
int16x4_t vqmovn_s32(int32x4_t a0);
uint8x8_t vqmovun_s16(int16x8_t a0);
uint16x4_t vreinterpret_u16_u8(uint8x8_t a0);
uint32x2_t vreinterpret_u32_u8(uint8x8_t a0);
int16x8_t vreinterpretq_s16_u16(uint16x8_t a0);
int32x4_t vrshlq_s32(int32x4_t a0, int32x4_t a1);
void vst1_lane_u16(void *p, uint16x4_t a, int imm);
void vst1_lane_u32(void *p, uint32x2_t a, int imm);
void vst1_lane_u8(uint8_t *p, uint8x8_t a, int imm);
void vst1_u8(uint8_t *p, uint8x8_t a);
uint16x8_t vsubl_u8(uint8x8_t a0, uint8x8_t a1);
void test_neon(
    size_t batch,
    const uint8_t* input_a,
    const uint8_t* input_b,
    uint8_t* output,
    const struct xnn_qu8_add_minmax_params* restrict params)
{
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  ((void)0);
  const uint8x8_t va_zero_point = vdup_n_u8(params->scalar.a_zero_point);
  const uint8x8_t vb_zero_point = vdup_n_u8(params->scalar.b_zero_point);
  const int32x4_t va_multiplier = vdupq_n_s32(params->scalar.a_multiplier);
  const int32x4_t vb_multiplier = vdupq_n_s32(params->scalar.b_multiplier);
  const int32x4_t vright_shift = vdupq_n_s32(-params->scalar.shift);
  const int16x8_t voutput_zero_point = vdupq_n_s16(params->scalar.output_zero_point);
  const uint8x8_t voutput_min = vdup_n_u8(params->scalar.output_min);
  const uint8x8_t voutput_max = vdup_n_u8(params->scalar.output_max);
  for (; batch >= 8 * sizeof(uint8_t); batch -= 8 * sizeof(uint8_t)) {
    const uint8x8_t va01234567 = vld1_u8(input_a); input_a += 8;
    const uint8x8_t vb01234567 = vld1_u8(input_b); input_b += 8;
    const int16x8_t vxa01234567 = vreinterpretq_s16_u16(vsubl_u8(va01234567, va_zero_point));
    const int16x8_t vxb01234567 = vreinterpretq_s16_u16(vsubl_u8(vb01234567, vb_zero_point));
    int32x4_t vacc0123 = vmulq_s32(vmovl_s16(vget_low_s16(vxa01234567)), va_multiplier);
    int32x4_t vacc4567 = vmulq_s32(vmovl_s16(vget_high_s16(vxa01234567)), va_multiplier);
    vacc0123 = vmlaq_s32(vacc0123, vmovl_s16(vget_low_s16(vxb01234567)), vb_multiplier);
    vacc4567 = vmlaq_s32(vacc4567, vmovl_s16(vget_high_s16(vxb01234567)), vb_multiplier);
    vacc0123 = vrshlq_s32(vacc0123, vright_shift);
    vacc4567 = vrshlq_s32(vacc4567, vright_shift);
    const int16x8_t vacc01234567 = vqaddq_s16(vcombine_s16(vqmovn_s32(vacc0123), vqmovn_s32(vacc4567)), voutput_zero_point);
    uint8x8_t vout01234567 = vqmovun_s16(vacc01234567);
    vout01234567 = vmax_u8(vout01234567, voutput_min);
    vout01234567 = vmin_u8(vout01234567, voutput_max);
    vst1_u8(output, vout01234567); output += 8;
  }
  if (batch != 0) {
    {
      const uint8x8_t va01234567 = vld1_u8(input_a);
      const uint8x8_t vb01234567 = vld1_u8(input_b);
      const int16x8_t vxa01234567 = vreinterpretq_s16_u16(vsubl_u8(va01234567, va_zero_point));
      const int16x8_t vxb01234567 = vreinterpretq_s16_u16(vsubl_u8(vb01234567, vb_zero_point));
      int32x4_t vacc0123 = vmulq_s32(vmovl_s16(vget_low_s16(vxa01234567)), va_multiplier);
      int32x4_t vacc4567 = vmulq_s32(vmovl_s16(vget_high_s16(vxa01234567)), va_multiplier);
      vacc0123 = vmlaq_s32(vacc0123, vmovl_s16(vget_low_s16(vxb01234567)), vb_multiplier);
      vacc4567 = vmlaq_s32(vacc4567, vmovl_s16(vget_high_s16(vxb01234567)), vb_multiplier);
      vacc0123 = vrshlq_s32(vacc0123, vright_shift);
      vacc4567 = vrshlq_s32(vacc4567, vright_shift);
      const int16x8_t vacc01234567 = vqaddq_s16(vcombine_s16(vqmovn_s32(vacc0123), vqmovn_s32(vacc4567)), voutput_zero_point);
      uint8x8_t vout01234567 = vqmovun_s16(vacc01234567);
      vout01234567 = vmax_u8(vout01234567, voutput_min);
      vout01234567 = vmin_u8(vout01234567, voutput_max);
      if (batch & (4 * sizeof(uint8_t))) {
        vst1_lane_u32((void*) output, vreinterpret_u32_u8(vout01234567), 0); output += 4;
        vout01234567 = vext_u8(vout01234567, vout01234567, 4);
      }
      if (batch & (2 * sizeof(uint8_t))) {
        vst1_lane_u16((void*) output, vreinterpret_u16_u8(vout01234567), 0); output += 2;
        vout01234567 = vext_u8(vout01234567, vout01234567, 2);
      }
      if (batch & (1 * sizeof(uint8_t))) {
        vst1_lane_u8(output, vout01234567, 0);
      }
    }
  }
}
