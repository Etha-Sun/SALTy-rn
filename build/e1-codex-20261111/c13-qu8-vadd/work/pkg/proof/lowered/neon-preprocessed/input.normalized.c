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
  uint8x8_t va_zero_point;
  qcpo_vdup_n_u8(&va_zero_point, params->scalar.a_zero_point);
  uint8x8_t vb_zero_point;
  qcpo_vdup_n_u8(&vb_zero_point, params->scalar.b_zero_point);
  int32x4_t va_multiplier;
  qcpo_vdupq_n_s32(&va_multiplier, params->scalar.a_multiplier);
  int32x4_t vb_multiplier;
  qcpo_vdupq_n_s32(&vb_multiplier, params->scalar.b_multiplier);
  int32x4_t vright_shift;
  qcpo_vdupq_n_s32(&vright_shift, -params->scalar.shift);
  int16x8_t voutput_zero_point;
  qcpo_vdupq_n_s16(&voutput_zero_point, params->scalar.output_zero_point);
  uint8x8_t voutput_min;
  qcpo_vdup_n_u8(&voutput_min, params->scalar.output_min);
  uint8x8_t voutput_max;
  qcpo_vdup_n_u8(&voutput_max, params->scalar.output_max);
  for (; batch >= 8 * sizeof(uint8_t); batch -= 8 * sizeof(uint8_t)) {
    uint8x8_t va01234567;
    qcpo_vld1_u8(&va01234567, input_a); input_a += 8;
    uint8x8_t vb01234567;
    qcpo_vld1_u8(&vb01234567, input_b); input_b += 8;
    uint16x8_t qcpv_h1;
    qcpo_vsubl_u8(&qcpv_h1, &va01234567, &va_zero_point);
    int16x8_t vxa01234567;
    qcpo_vreinterpretq_s16_u16(&vxa01234567, &qcpv_h1);
    uint16x8_t qcpv_h2;
    qcpo_vsubl_u8(&qcpv_h2, &vb01234567, &vb_zero_point);
    int16x8_t vxb01234567;
    qcpo_vreinterpretq_s16_u16(&vxb01234567, &qcpv_h2);
    int16x4_t qcpv_h3;
    qcpo_vget_low_s16(&qcpv_h3, &vxa01234567);
    int32x4_t qcpv_h4;
    qcpo_vmovl_s16(&qcpv_h4, &qcpv_h3);
    int32x4_t vacc0123;
    qcpo_vmulq_s32(&vacc0123, &qcpv_h4, &va_multiplier);
    int16x4_t qcpv_h5;
    qcpo_vget_high_s16(&qcpv_h5, &vxa01234567);
    int32x4_t qcpv_h6;
    qcpo_vmovl_s16(&qcpv_h6, &qcpv_h5);
    int32x4_t vacc4567;
    qcpo_vmulq_s32(&vacc4567, &qcpv_h6, &va_multiplier);
    int16x4_t qcpv_h7;
    qcpo_vget_low_s16(&qcpv_h7, &vxb01234567);
    int32x4_t qcpv_h8;
    qcpo_vmovl_s16(&qcpv_h8, &qcpv_h7);
    {
      int32x4_t qcpv_t1;
      qcpo_vmlaq_s32(&qcpv_t1, &vacc0123, &qcpv_h8, &vb_multiplier);
      qcp_copy_int32x4_t(&vacc0123, &qcpv_t1);
    }
    int16x4_t qcpv_h9;
    qcpo_vget_high_s16(&qcpv_h9, &vxb01234567);
    int32x4_t qcpv_h10;
    qcpo_vmovl_s16(&qcpv_h10, &qcpv_h9);
    {
      int32x4_t qcpv_t2;
      qcpo_vmlaq_s32(&qcpv_t2, &vacc4567, &qcpv_h10, &vb_multiplier);
      qcp_copy_int32x4_t(&vacc4567, &qcpv_t2);
    }
    {
      int32x4_t qcpv_t3;
      qcpo_vrshlq_s32(&qcpv_t3, &vacc0123, &vright_shift);
      qcp_copy_int32x4_t(&vacc0123, &qcpv_t3);
    }
    {
      int32x4_t qcpv_t4;
      qcpo_vrshlq_s32(&qcpv_t4, &vacc4567, &vright_shift);
      qcp_copy_int32x4_t(&vacc4567, &qcpv_t4);
    }
    int16x4_t qcpv_h11;
    qcpo_vqmovn_s32(&qcpv_h11, &vacc0123);
    int16x4_t qcpv_h12;
    qcpo_vqmovn_s32(&qcpv_h12, &vacc4567);
    int16x8_t qcpv_h13;
    qcpo_vcombine_s16(&qcpv_h13, &qcpv_h11, &qcpv_h12);
    int16x8_t vacc01234567;
    qcpo_vqaddq_s16(&vacc01234567, &qcpv_h13, &voutput_zero_point);
    uint8x8_t vout01234567;
    qcpo_vqmovun_s16(&vout01234567, &vacc01234567);
    {
      uint8x8_t qcpv_t5;
      qcpo_vmax_u8(&qcpv_t5, &vout01234567, &voutput_min);
      qcp_copy_uint8x8_t(&vout01234567, &qcpv_t5);
    }
    {
      uint8x8_t qcpv_t6;
      qcpo_vmin_u8(&qcpv_t6, &vout01234567, &voutput_max);
      qcp_copy_uint8x8_t(&vout01234567, &qcpv_t6);
    }
    qcpo_vst1_u8(output, &vout01234567); output += 8;
  }
  if (batch != 0) {
    {
      uint8x8_t va01234567;
      qcpo_vld1_u8(&va01234567, input_a);
      uint8x8_t vb01234567;
      qcpo_vld1_u8(&vb01234567, input_b);
      uint16x8_t qcpv_h14;
      qcpo_vsubl_u8(&qcpv_h14, &va01234567, &va_zero_point);
      int16x8_t vxa01234567;
      qcpo_vreinterpretq_s16_u16(&vxa01234567, &qcpv_h14);
      uint16x8_t qcpv_h15;
      qcpo_vsubl_u8(&qcpv_h15, &vb01234567, &vb_zero_point);
      int16x8_t vxb01234567;
      qcpo_vreinterpretq_s16_u16(&vxb01234567, &qcpv_h15);
      int16x4_t qcpv_h16;
      qcpo_vget_low_s16(&qcpv_h16, &vxa01234567);
      int32x4_t qcpv_h17;
      qcpo_vmovl_s16(&qcpv_h17, &qcpv_h16);
      int32x4_t vacc0123;
      qcpo_vmulq_s32(&vacc0123, &qcpv_h17, &va_multiplier);
      int16x4_t qcpv_h18;
      qcpo_vget_high_s16(&qcpv_h18, &vxa01234567);
      int32x4_t qcpv_h19;
      qcpo_vmovl_s16(&qcpv_h19, &qcpv_h18);
      int32x4_t vacc4567;
      qcpo_vmulq_s32(&vacc4567, &qcpv_h19, &va_multiplier);
      int16x4_t qcpv_h20;
      qcpo_vget_low_s16(&qcpv_h20, &vxb01234567);
      int32x4_t qcpv_h21;
      qcpo_vmovl_s16(&qcpv_h21, &qcpv_h20);
      {
        int32x4_t qcpv_t7;
        qcpo_vmlaq_s32(&qcpv_t7, &vacc0123, &qcpv_h21, &vb_multiplier);
        qcp_copy_int32x4_t(&vacc0123, &qcpv_t7);
      }
      int16x4_t qcpv_h22;
      qcpo_vget_high_s16(&qcpv_h22, &vxb01234567);
      int32x4_t qcpv_h23;
      qcpo_vmovl_s16(&qcpv_h23, &qcpv_h22);
      {
        int32x4_t qcpv_t8;
        qcpo_vmlaq_s32(&qcpv_t8, &vacc4567, &qcpv_h23, &vb_multiplier);
        qcp_copy_int32x4_t(&vacc4567, &qcpv_t8);
      }
      {
        int32x4_t qcpv_t9;
        qcpo_vrshlq_s32(&qcpv_t9, &vacc0123, &vright_shift);
        qcp_copy_int32x4_t(&vacc0123, &qcpv_t9);
      }
      {
        int32x4_t qcpv_t10;
        qcpo_vrshlq_s32(&qcpv_t10, &vacc4567, &vright_shift);
        qcp_copy_int32x4_t(&vacc4567, &qcpv_t10);
      }
      int16x4_t qcpv_h24;
      qcpo_vqmovn_s32(&qcpv_h24, &vacc0123);
      int16x4_t qcpv_h25;
      qcpo_vqmovn_s32(&qcpv_h25, &vacc4567);
      int16x8_t qcpv_h26;
      qcpo_vcombine_s16(&qcpv_h26, &qcpv_h24, &qcpv_h25);
      int16x8_t vacc01234567;
      qcpo_vqaddq_s16(&vacc01234567, &qcpv_h26, &voutput_zero_point);
      uint8x8_t vout01234567;
      qcpo_vqmovun_s16(&vout01234567, &vacc01234567);
      {
        uint8x8_t qcpv_t11;
        qcpo_vmax_u8(&qcpv_t11, &vout01234567, &voutput_min);
        qcp_copy_uint8x8_t(&vout01234567, &qcpv_t11);
      }
      {
        uint8x8_t qcpv_t12;
        qcpo_vmin_u8(&qcpv_t12, &vout01234567, &voutput_max);
        qcp_copy_uint8x8_t(&vout01234567, &qcpv_t12);
      }
      if (batch & (4 * sizeof(uint8_t))) {
        uint32x2_t qcpv_h27;
        qcpo_vreinterpret_u32_u8(&qcpv_h27, &vout01234567);
        qcpo_vst1_lane_u32((void*) output, &qcpv_h27, 0); output += 4;
        uint8x8_t qcpv_dup1;
        qcp_copy_uint8x8_t(&qcpv_dup1, &vout01234567);
        {
          uint8x8_t qcpv_t13;
          qcpo_vext_u8(&qcpv_t13, &vout01234567, &qcpv_dup1, 4);
          qcp_copy_uint8x8_t(&vout01234567, &qcpv_t13);
        }
      }
      if (batch & (2 * sizeof(uint8_t))) {
        uint16x4_t qcpv_h28;
        qcpo_vreinterpret_u16_u8(&qcpv_h28, &vout01234567);
        qcpo_vst1_lane_u16((void*) output, &qcpv_h28, 0); output += 2;
        uint8x8_t qcpv_dup2;
        qcp_copy_uint8x8_t(&qcpv_dup2, &vout01234567);
        {
          uint8x8_t qcpv_t14;
          qcpo_vext_u8(&qcpv_t14, &vout01234567, &qcpv_dup2, 2);
          qcp_copy_uint8x8_t(&vout01234567, &qcpv_t14);
        }
      }
      if (batch & (1 * sizeof(uint8_t))) {
        qcpo_vst1_lane_u8(output, &vout01234567, 0);
      }
    }
  }
}
