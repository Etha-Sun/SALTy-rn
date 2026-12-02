/*@ Import Coq Require Import C17Neon.NeonMatchFacts */
/*@ Extern Coq (c17_nones:Z->list (option Z)) */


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
/*@ Import Coq Require Import NeonLib.NeonLib */
/*@ Extern Coq (UCharArray::full : Z -> Z -> list Z -> Assertion)
               (UCharArray::undef_full : Z -> Z -> Assertion)
               (UShortArray::full : Z -> Z -> list Z -> Assertion)
               (UShortArray::undef_full : Z -> Z -> Assertion)
               (UIntArray::full : Z -> Z -> list Z -> Assertion)
               (UIntArray::undef_full : Z -> Z -> Assertion)
               (UInt64Array::full : Z -> Z -> list Z -> Assertion)
               (UInt64Array::undef_full : Z -> Z -> Assertion)
               (IntArray::full : Z -> Z -> list Z -> Assertion)
               (IntArray::undef_full : Z -> Z -> Assertion)
               (CharArray::full : Z -> Z -> list Z -> Assertion)
               (CharArray::undef_full : Z -> Z -> Assertion)
               (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
               (FloatArray::undef_full : Z -> Z -> Assertion)
               (some_all : {A} -> list A -> list (option A))
               (some_pre : {A} -> list A -> Z -> list (option A))
               (bits32 : fp32 -> Z)
               (win_get : {A} -> Z -> Z -> list A -> list A)
               (n_vmulq_f32 : list Z -> list Z -> list Z)
               (n_vmulq_f32_rel : list Z -> list Z -> list Z -> Prop)
               (n_vaddq_f32 : list Z -> list Z -> list Z)
               (n_vaddq_f32_rel : list Z -> list Z -> list Z -> Prop)
               (n_vsubq_f32 : list Z -> list Z -> list Z)
               (n_vdivq_f32 : list Z -> list Z -> list Z)
               (n_vmaxq_f32 : list Z -> list Z -> list Z)
               (n_vminq_f32 : list Z -> list Z -> list Z)
               (n_vabsq_f32 : list Z -> list Z)
               (n_vnegq_f32 : list Z -> list Z)
               (n_vsqrtq_f32 : list Z -> list Z)
               (n_vfmaq_f32 : list Z -> list Z -> list Z -> list Z)
               (n_vfmaq_f32_rel : list Z -> list Z -> list Z -> list Z -> Prop)
               (n_vfmsq_f32 : list Z -> list Z -> list Z -> list Z)
               (n_vfmsq_f32_rel : list Z -> list Z -> list Z -> list Z -> Prop)
               (n_vmlaq_f32 : list Z -> list Z -> list Z -> list Z)
               (n_vmlaq_f32_rel : list Z -> list Z -> list Z -> list Z -> Prop)
               (n_vmlsq_f32 : list Z -> list Z -> list Z -> list Z)
               (n_vmlsq_f32_rel : list Z -> list Z -> list Z -> list Z -> Prop)
               (n_vdupq_n_f32 : fp32 -> list Z)
               (n_vcvtq_f32_s32 : list Z -> list Z)
               (n_vcvtnq_s32_f32 : list Z -> list Z)
               (n_vmax_f32 : list Z -> list Z -> list Z)
               (n_vpmax_f32 : list Z -> list Z -> list Z)
               (n_vget_low_f32 : list Z -> list Z)
               (n_vget_high_f32 : list Z -> list Z)
               (n_vget_lane_f32 : list Z -> Z -> Z)
               (n_vbslq_f32 : list Z -> list Z -> list Z -> list Z)
               (n_vreinterpretq_s32_f32 : list Z -> list Z)
               (n_vreinterpretq_f32_s32 : list Z -> list Z)
               (n_vreinterpretq_u32_f32 : list Z -> list Z)
               (n_vreinterpretq_f32_u32 : list Z -> list Z)
               (n_vdupq_n_s32 : Z -> list Z)
               (n_vmovq_n_s32 : Z -> list Z)
               (n_vandq_s32 : list Z -> list Z -> list Z)
               (n_vorrq_s32 : list Z -> list Z -> list Z)
               (n_vcltq_s32 : list Z -> list Z -> list Z)
               (n_vmulq_s32 : list Z -> list Z -> list Z)
               (n_vmlaq_s32 : list Z -> list Z -> list Z -> list Z)
               (n_vrshlq_s32 : list Z -> list Z -> list Z)
               (n_vshlq_n_u32 : list Z -> Z -> list Z)
               (n_vqmovn_s32 : list Z -> list Z)
               (n_vmovl_s16 : list Z -> list Z)
               (n_vdupq_n_s16 : Z -> list Z)
               (n_vqaddq_s16 : list Z -> list Z -> list Z)
               (n_vcombine_s16 : list Z -> list Z -> list Z)
               (n_vget_low_s16 : list Z -> list Z)
               (n_vget_high_s16 : list Z -> list Z)
               (n_vqmovn_s16 : list Z -> list Z)
               (n_vaddw_s8 : list Z -> list Z -> list Z)
               (n_vsubl_s8 : list Z -> list Z -> list Z)
               (n_vdupq_n_s8 : Z -> list Z)
               (n_vdupq_n_u8 : Z -> list Z)
               (n_vdup_n_s8 : Z -> list Z)
               (n_vmaxq_s8 : list Z -> list Z -> list Z)
               (n_vminq_s8 : list Z -> list Z -> list Z)
               (n_vmax_s8 : list Z -> list Z -> list Z)
               (n_vmin_s8 : list Z -> list Z -> list Z)
               (n_vpmax_s8 : list Z -> list Z -> list Z)
               (n_vpmin_s8 : list Z -> list Z -> list Z)
               (n_vget_low_s8 : list Z -> list Z)
               (n_vget_high_s8 : list Z -> list Z)
               (n_vext_s8 : list Z -> list Z -> Z -> list Z)
               (n_vmaxq_u8 : list Z -> list Z -> list Z)
               (n_vminq_u8 : list Z -> list Z -> list Z)
               (n_vmax_u8 : list Z -> list Z -> list Z)
               (n_vmin_u8 : list Z -> list Z -> list Z)
               (n_vpmax_u8 : list Z -> list Z -> list Z)
               (n_vpmin_u8 : list Z -> list Z -> list Z)
               (n_vget_low_u8 : list Z -> list Z)
               (n_vget_high_u8 : list Z -> list Z)
               (n_vext_u8 : list Z -> list Z -> Z -> list Z)
               (n_vget_lane_s8 : list Z -> Z -> Z)
               (n_vget_lane_u8 : list Z -> Z -> Z)
               (n_vcombine_s8 : list Z -> list Z -> list Z)
               (n_vqtbl4q_u8 : list Z -> list Z -> list Z)
               (n_vreinterpret_u16_s8 : list Z -> list Z)
               (n_vreinterpret_u32_s8 : list Z -> list Z)
               (n_vreinterpret_u16_u8 : list Z -> list Z)
               (n_vreinterpret_u32_u8 : list Z -> list Z)
               (n_vshrq_n_s32 : list Z -> Z -> list Z)
               (n_vmlal_lane_s16 : list Z -> list Z -> list Z -> Z -> list Z)
               (n_vmovl_s8 : list Z -> list Z)
               (n_vshl_n_s8 : list Z -> Z -> list Z)
               (n_vand_s8 : list Z -> list Z -> list Z)
               (n_vmov_n_s8 : Z -> list Z)
               (n_vdupq_lane_f32 : list Z -> Z -> list Z)
               (n_vmovq_n_f32 : fp32 -> list Z)
               (n_vfmaq_laneq_f32 : list Z -> list Z -> list Z -> Z -> list Z)
               (n_vfmaq_laneq_f32_rel : list Z -> list Z -> list Z -> Z -> list Z -> Prop)
               (n_vzip1q_f32 : list Z -> list Z -> list Z)
               (n_vzip2q_f32 : list Z -> list Z -> list Z)
               (n_vdupq_n_u32 : Z -> list Z)
               (n_vaddq_u32 : list Z -> list Z -> list Z)
               (n_vcgtq_f32 : list Z -> list Z -> list Z)
               (n_vbslq_u32 : list Z -> list Z -> list Z -> list Z)
               (n_vget_low_u32 : list Z -> list Z)
               (n_vget_high_u32 : list Z -> list Z)
               (n_vld1q_f32 : list fp32 -> list Z)
               (n_vld1q_f32_mix_rel : Z -> list (option fp32) -> list Z -> Prop)
               (n_vld1q_f32_part_rel : Z -> Z -> list fp32 -> list Z -> Prop)
               (FloatArray::mixed_full : Z -> Z -> list (option fp32) -> Assertion)
               (n_vld1_f32 : list fp32 -> list Z)
               (n_vld1q_dup_f32 : list fp32 -> list Z)
               (n_vld1_dup_f32 : list fp32 -> list Z)
               (n_vld1q_s8 : list Z -> list Z)
               (n_vld1q_u8 : list Z -> list Z)
               (n_vld1q_s32 : list Z -> list Z)
               (n_vld1q_dup_s32 : list Z -> list Z)
               (n_vld1_s8 : list Z -> list Z)
               (n_vld1_u8 : list Z -> list Z)
               (n_vst1q_f32 : list Z -> list fp32)
               (n_vld1q_lane_f32 : list fp32 -> list Z -> Z -> list Z)
               (n_vld1q_u32 : list Z -> list Z)
               (n_vld1q_u32_mix_rel : Z -> list (option Z) -> list Z -> Prop)
               (n_vld1q_u32_part_rel : Z -> Z -> list Z -> list Z -> Prop)
               (UIntArray::mixed_full : Z -> Z -> list (option Z) -> Assertion)
               (n_vst1q_u32 : list Z -> list Z)
               (n_vst1_u32 : list Z -> list Z)
               (n_vst1q_lane_f32 : list Z -> Z -> list fp32)
               (n_vst1_f32 : list Z -> list fp32)
               (n_vst1q_s8 : list Z -> list Z)
               (n_vst1q_u8 : list Z -> list Z)
               (n_vst1_s8 : list Z -> list Z)
               (n_vst1_u8 : list Z -> list Z)
               (n_vst1_lane_f32 : list Z -> Z -> list fp32)
               (n_vst1_lane_s8 : list Z -> Z -> list Z)
               (n_vst1_lane_u8 : list Z -> Z -> list Z)
               (n_vst1_lane_u16 : list Z -> Z -> list Z)
               (n_vst1_lane_u32 : list Z -> Z -> list Z)
               (n_vst1_lane_u16_sb : list Z -> Z -> list Z)
               (n_vst1_lane_u32_sb : list Z -> Z -> list Z)
               (n_vandq_u32 : list Z -> list Z -> list Z)
               (n_vextq_f32 : list Z -> list Z -> Z -> list Z)
               (n_vfmaq_lane_f32 : list Z -> list Z -> list Z -> Z -> list Z)
               (n_vfmaq_lane_f32_rel : list Z -> list Z -> list Z -> Z -> list Z -> Prop)
               (n_vmovq_n_s16 : Z -> list Z)
               (n_vaddw_s16 : list Z -> list Z -> list Z)
               (n_vaddq_s32 : list Z -> list Z -> list Z)
               (n_vadd_s32 : list Z -> list Z -> list Z)
               (n_vadd_u32 : list Z -> list Z -> list Z)
               (n_vget_low_s32 : list Z -> list Z)
               (n_vextq_s32 : list Z -> list Z -> Z -> list Z)
               (n_vextq_u32 : list Z -> list Z -> Z -> list Z)
               (n_vgetq_lane_s32 : list Z -> Z -> Z)
               (n_vgetq_lane_u32 : list Z -> Z -> Z)
               (n_vaddw_u16 : list Z -> list Z -> list Z)
               (n_vaddw_u8 : list Z -> list Z -> list Z)
               (n_vget_low_u16 : list Z -> list Z)
               (n_vget_high_u16 : list Z -> list Z)
               (n_vmovq_n_u16 : Z -> list Z)
               (n_vdupq_n_u16 : Z -> list Z)
               (n_vmov_n_u32 : Z -> list Z)
               (n_vdup_n_u32 : Z -> list Z)
               (n_vzip_u32 : list Z -> list Z -> list Z)
               (n_vadd_u16 : list Z -> list Z -> list Z)
               (n_vand_u16 : list Z -> list Z -> list Z)
               (n_vorr_u16 : list Z -> list Z -> list Z)
               (n_vbsl_u16 : list Z -> list Z -> list Z -> list Z)
               (n_vaddq_u16 : list Z -> list Z -> list Z)
               (n_vandq_u16 : list Z -> list Z -> list Z)
               (n_vorrq_u16 : list Z -> list Z -> list Z)
               (n_vbslq_u16 : list Z -> list Z -> list Z -> list Z)
               (n_vcgtq_u32 : list Z -> list Z -> list Z)
               (n_vcombine_u16 : list Z -> list Z -> list Z)
               (n_vext_u16 : list Z -> list Z -> Z -> list Z)
               (n_vmaxq_u32 : list Z -> list Z -> list Z)
               (n_vmovn_u32 : list Z -> list Z)
               (n_vreinterpret_u32_u16 : list Z -> list Z)
               (n_vshrn_n_u32 : list Z -> Z -> list Z)
               (n_vdup_n_u8 : Z -> list Z)
               (n_vsubl_u8 : list Z -> list Z -> list Z)
               (n_vreinterpretq_s16_u16 : list Z -> list Z)
               (n_vqmovun_s16 : list Z -> list Z)
               (n_vcaltq_f32 : list Z -> list Z -> list Z)
               (n_vmovq_n_u32 : Z -> list Z)
               (n_vorrq_u32 : list Z -> list Z -> list Z)
               (n_vbslq_s16 : list Z -> list Z -> list Z -> list Z)
               (n_vcltq_s16 : list Z -> list Z -> list Z)
               (n_vqrdmulhq_s16 : list Z -> list Z -> list Z)
               (n_vshlq_n_s16 : list Z -> Z -> list Z)
               (n_vsubw_s8 : list Z -> list Z -> list Z)
               (n_vmull_s16 : list Z -> list Z -> list Z)
               (n_vqsubq_s32 : list Z -> list Z -> list Z)
               (n_vqmovn_high_s32 : list Z -> list Z -> list Z)
               (n_vld1_s32 : list Z -> list Z)
               (n_vld1_u32 : list Z -> list Z)
               (n_vst1_s32 : list Z -> list Z)
               (n_vst1q_s32 : list Z -> list Z)
               (n_vst1_u16 : list Z -> list Z)
               (n_vst1q_u16 : list Z -> list Z)
               (n_vld1_lane_u32 : list Z -> list Z -> Z -> list Z)
               (n_vld2_lane_u32 : list Z -> list Z -> Z -> list Z)
               (n_tuple_get_uint32x2x2_t : list Z -> Z -> list Z)
               (n_tuple_set_uint32x2x2_t : list Z -> list Z -> Z -> list Z)
               (n_tuple_set_uint32x2x2_t_mixed : list (option Z) -> list Z -> Z -> list (option Z)) */
void qcp_copy_int32x2_t(int32x2_t *dst, const int32x2_t *src) /*@ With (V : list Z) Require UIntArray::undef_full(dst->s, 2) * UIntArray::full(src->s, 2, V) Ensure UIntArray::full(src@pre->s, 2, V) * UIntArray::full(dst@pre->s, 2, V) */;
void qcp_copy_uint16x8_t(uint16x8_t *dst, const uint16x8_t *src) /*@ With (V : list Z) Require UShortArray::undef_full(dst->s, 8) * UShortArray::full(src->s, 8, V) Ensure UShortArray::full(src@pre->s, 8, V) * UShortArray::full(dst@pre->s, 8, V) */;
void qcp_copy_uint32x2x2_t(uint32x2x2_t *dst, const uint32x2x2_t *src) /*@ With (V : list Z) Require UIntArray::undef_full(dst->s, 4) * UIntArray::full(src->s, 4, V) Ensure UIntArray::full(src@pre->s, 4, V) * UIntArray::full(dst@pre->s, 4, V) */;
void qcp_copy_float32x4_t(float32x4_t *dst, const float32x4_t *src) /*@ With (V : list Z) Require UIntArray::undef_full(dst->s, 4) * UIntArray::full(src->s, 4, V) Ensure UIntArray::full(src@pre->s, 4, V) * UIntArray::full(dst@pre->s, 4, V) */;
void qcp_copy_float32x2_t(float32x2_t *dst, const float32x2_t *src) /*@ With (V : list Z) Require UIntArray::undef_full(dst->s, 2) * UIntArray::full(src->s, 2, V) Ensure UIntArray::full(src@pre->s, 2, V) * UIntArray::full(dst@pre->s, 2, V) */;
void qcp_copy_int32x4_t(int32x4_t *dst, const int32x4_t *src) /*@ With (V : list Z) Require UIntArray::undef_full(dst->s, 4) * UIntArray::full(src->s, 4, V) Ensure UIntArray::full(src@pre->s, 4, V) * UIntArray::full(dst@pre->s, 4, V) */;
void qcp_copy_uint32x4_t(uint32x4_t *dst, const uint32x4_t *src) /*@ With (V : list Z) Require UIntArray::undef_full(dst->s, 4) * UIntArray::full(src->s, 4, V) Ensure UIntArray::full(src@pre->s, 4, V) * UIntArray::full(dst@pre->s, 4, V) */;
void qcp_copy_uint32x2_t(uint32x2_t *dst, const uint32x2_t *src) /*@ With (V : list Z) Require UIntArray::undef_full(dst->s, 2) * UIntArray::full(src->s, 2, V) Ensure UIntArray::full(src@pre->s, 2, V) * UIntArray::full(dst@pre->s, 2, V) */;
void qcp_copy_int16x8_t(int16x8_t *dst, const int16x8_t *src) /*@ With (V : list Z) Require UShortArray::undef_full(dst->s, 8) * UShortArray::full(src->s, 8, V) Ensure UShortArray::full(src@pre->s, 8, V) * UShortArray::full(dst@pre->s, 8, V) */;
void qcp_copy_int16x4_t(int16x4_t *dst, const int16x4_t *src) /*@ With (V : list Z) Require UShortArray::undef_full(dst->s, 4) * UShortArray::full(src->s, 4, V) Ensure UShortArray::full(src@pre->s, 4, V) * UShortArray::full(dst@pre->s, 4, V) */;
void qcp_copy_uint16x4_t(uint16x4_t *dst, const uint16x4_t *src) /*@ With (V : list Z) Require UShortArray::undef_full(dst->s, 4) * UShortArray::full(src->s, 4, V) Ensure UShortArray::full(src@pre->s, 4, V) * UShortArray::full(dst@pre->s, 4, V) */;
void qcp_copy_int8x16_t(int8x16_t *dst, const int8x16_t *src) /*@ With (V : list Z) Require UCharArray::undef_full(dst->s, 16) * UCharArray::full(src->s, 16, V) Ensure UCharArray::full(src@pre->s, 16, V) * UCharArray::full(dst@pre->s, 16, V) */;
void qcp_copy_uint8x16_t(uint8x16_t *dst, const uint8x16_t *src) /*@ With (V : list Z) Require UCharArray::undef_full(dst->s, 16) * UCharArray::full(src->s, 16, V) Ensure UCharArray::full(src@pre->s, 16, V) * UCharArray::full(dst@pre->s, 16, V) */;
void qcp_copy_int8x8_t(int8x8_t *dst, const int8x8_t *src) /*@ With (V : list Z) Require UCharArray::undef_full(dst->s, 8) * UCharArray::full(src->s, 8, V) Ensure UCharArray::full(src@pre->s, 8, V) * UCharArray::full(dst@pre->s, 8, V) */;
void qcp_copy_uint8x8_t(uint8x8_t *dst, const uint8x8_t *src) /*@ With (V : list Z) Require UCharArray::undef_full(dst->s, 8) * UCharArray::full(src->s, 8, V) Ensure UCharArray::full(src@pre->s, 8, V) * UCharArray::full(dst@pre->s, 8, V) */;
void qcp_copy_uint8x16x4_t(uint8x16x4_t *dst, const uint8x16x4_t *src) /*@ With (V : list Z) Require UCharArray::undef_full(dst->s, 64) * UCharArray::full(src->s, 64, V) Ensure UCharArray::full(src@pre->s, 64, V) * UCharArray::full(dst@pre->s, 64, V) */;
void qcpo_vmulq_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure exists (R : list Z), n_vmulq_f32_rel(X0, X1, R) && UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, R) */;
void qcpo_vaddq_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure exists (R : list Z), n_vaddq_f32_rel(X0, X1, R) && UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, R) */;
void qcpo_vsubq_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vsubq_f32(X0, X1)) */;
void qcpo_vdivq_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vdivq_f32(X0, X1)) */;
void qcpo_vmaxq_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vmaxq_f32(X0, X1)) */;
void qcpo_vminq_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vminq_f32(X0, X1)) */;
void qcpo_vabsq_f32(float32x4_t *qcp_r, const float32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vabsq_f32(X0)) */;
void qcpo_vnegq_f32(float32x4_t *qcp_r, const float32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vnegq_f32(X0)) */;
void qcpo_vsqrtq_f32(float32x4_t *qcp_r, const float32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vsqrtq_f32(X0)) */;
void qcpo_vfmaq_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1, const float32x4_t *a2) /*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::full(a2->s, 4, X2) * UIntArray::undef_full(qcp_r->s, 4) Ensure exists (R : list Z), n_vfmaq_f32_rel(X0, X1, X2, R) && UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(a2@pre->s, 4, X2) * UIntArray::full(qcp_r@pre->s, 4, R) */;
void qcpo_vfmsq_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1, const float32x4_t *a2) /*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::full(a2->s, 4, X2) * UIntArray::undef_full(qcp_r->s, 4) Ensure exists (R : list Z), n_vfmsq_f32_rel(X0, X1, X2, R) && UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(a2@pre->s, 4, X2) * UIntArray::full(qcp_r@pre->s, 4, R) */;
void qcpo_vmlaq_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1, const float32x4_t *a2) /*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::full(a2->s, 4, X2) * UIntArray::undef_full(qcp_r->s, 4) Ensure exists (R : list Z), n_vmlaq_f32_rel(X0, X1, X2, R) && UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(a2@pre->s, 4, X2) * UIntArray::full(qcp_r@pre->s, 4, R) */;
void qcpo_vmlsq_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1, const float32x4_t *a2) /*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::full(a2->s, 4, X2) * UIntArray::undef_full(qcp_r->s, 4) Ensure exists (R : list Z), n_vmlsq_f32_rel(X0, X1, X2, R) && UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(a2@pre->s, 4, X2) * UIntArray::full(qcp_r@pre->s, 4, R) */;
void qcpo_vdupq_n_f32(float32x4_t *qcp_r, float a0) /*@ Require UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(qcp_r@pre->s, 4, n_vdupq_n_f32(a0@pre)) */;
void qcpo_vcvtq_f32_s32(float32x4_t *qcp_r, const int32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vcvtq_f32_s32(X0)) */;
void qcpo_vcvtnq_s32_f32(int32x4_t *qcp_r, const float32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vcvtnq_s32_f32(X0)) */;
void qcpo_vmax_f32(float32x2_t *qcp_r, const float32x2_t *a0, const float32x2_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 2, X0) * UIntArray::full(a1->s, 2, X1) * UIntArray::undef_full(qcp_r->s, 2) Ensure UIntArray::full(a0@pre->s, 2, X0) * UIntArray::full(a1@pre->s, 2, X1) * UIntArray::full(qcp_r@pre->s, 2, n_vmax_f32(X0, X1)) */;
void qcpo_vpmax_f32(float32x2_t *qcp_r, const float32x2_t *a0, const float32x2_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 2, X0) * UIntArray::full(a1->s, 2, X1) * UIntArray::undef_full(qcp_r->s, 2) Ensure UIntArray::full(a0@pre->s, 2, X0) * UIntArray::full(a1@pre->s, 2, X1) * UIntArray::full(qcp_r@pre->s, 2, n_vpmax_f32(X0, X1)) */;
void qcpo_vget_low_f32(float32x2_t *qcp_r, const float32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 2) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 2, n_vget_low_f32(X0)) */;
void qcpo_vget_high_f32(float32x2_t *qcp_r, const float32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 2) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 2, n_vget_high_f32(X0)) */;
float qcpo_vget_lane_f32(const float32x2_t *a0, int a1) /*@ With (X0 : list Z) Require 0 <= a1 && a1 <= 1 && UIntArray::full(a0->s, 2, X0) Ensure bits32(__return) == n_vget_lane_f32(X0, a1@pre) && UIntArray::full(a0@pre->s, 2, X0) */;
void qcpo_vbslq_f32(float32x4_t *qcp_r, const uint32x4_t *a0, const float32x4_t *a1, const float32x4_t *a2) /*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::full(a2->s, 4, X2) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(a2@pre->s, 4, X2) * UIntArray::full(qcp_r@pre->s, 4, n_vbslq_f32(X0, X1, X2)) */;
void qcpo_vreinterpretq_s32_f32(int32x4_t *qcp_r, const float32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vreinterpretq_s32_f32(X0)) */;
void qcpo_vreinterpretq_f32_s32(float32x4_t *qcp_r, const int32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vreinterpretq_f32_s32(X0)) */;
void qcpo_vreinterpretq_u32_f32(uint32x4_t *qcp_r, const float32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vreinterpretq_u32_f32(X0)) */;
void qcpo_vreinterpretq_f32_u32(float32x4_t *qcp_r, const uint32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vreinterpretq_f32_u32(X0)) */;
void qcpo_vdupq_n_s32(int32x4_t *qcp_r, int32_t a0) /*@ Require UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(qcp_r@pre->s, 4, n_vdupq_n_s32(a0@pre)) */;
void qcpo_vmovq_n_s32(int32x4_t *qcp_r, int32_t a0) /*@ Require UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(qcp_r@pre->s, 4, n_vmovq_n_s32(a0@pre)) */;
void qcpo_vandq_s32(int32x4_t *qcp_r, const int32x4_t *a0, const int32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vandq_s32(X0, X1)) */;
void qcpo_vorrq_s32(int32x4_t *qcp_r, const int32x4_t *a0, const int32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vorrq_s32(X0, X1)) */;
void qcpo_vcltq_s32(uint32x4_t *qcp_r, const int32x4_t *a0, const int32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vcltq_s32(X0, X1)) */;
void qcpo_vmulq_s32(int32x4_t *qcp_r, const int32x4_t *a0, const int32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vmulq_s32(X0, X1)) */;
void qcpo_vmlaq_s32(int32x4_t *qcp_r, const int32x4_t *a0, const int32x4_t *a1, const int32x4_t *a2) /*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::full(a2->s, 4, X2) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(a2@pre->s, 4, X2) * UIntArray::full(qcp_r@pre->s, 4, n_vmlaq_s32(X0, X1, X2)) */;
void qcpo_vrshlq_s32(int32x4_t *qcp_r, const int32x4_t *a0, const int32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vrshlq_s32(X0, X1)) */;
void qcpo_vshlq_n_u32(uint32x4_t *qcp_r, const uint32x4_t *a0, int a1) /*@ With (X0 : list Z) Require 0 <= a1 && a1 <= 31 && UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vshlq_n_u32(X0, a1@pre)) */;
void qcpo_vqmovn_s32(int16x4_t *qcp_r, const int32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UShortArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UShortArray::full(qcp_r@pre->s, 4, n_vqmovn_s32(X0)) */;
void qcpo_vmovl_s16(int32x4_t *qcp_r, const int16x4_t *a0) /*@ With (X0 : list Z) Require UShortArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UShortArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vmovl_s16(X0)) */;
void qcpo_vdupq_n_s16(int16x8_t *qcp_r, int16_t a0) /*@ Require UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(qcp_r@pre->s, 8, n_vdupq_n_s16(a0@pre)) */;
void qcpo_vqaddq_s16(int16x8_t *qcp_r, const int16x8_t *a0, const int16x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 8, X0) * UShortArray::full(a1->s, 8, X1) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UShortArray::full(a1@pre->s, 8, X1) * UShortArray::full(qcp_r@pre->s, 8, n_vqaddq_s16(X0, X1)) */;
void qcpo_vcombine_s16(int16x8_t *qcp_r, const int16x4_t *a0, const int16x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 4, X0) * UShortArray::full(a1->s, 4, X1) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 4, X0) * UShortArray::full(a1@pre->s, 4, X1) * UShortArray::full(qcp_r@pre->s, 8, n_vcombine_s16(X0, X1)) */;
void qcpo_vget_low_s16(int16x4_t *qcp_r, const int16x8_t *a0) /*@ With (X0 : list Z) Require UShortArray::full(a0->s, 8, X0) * UShortArray::undef_full(qcp_r->s, 4) Ensure UShortArray::full(a0@pre->s, 8, X0) * UShortArray::full(qcp_r@pre->s, 4, n_vget_low_s16(X0)) */;
void qcpo_vget_high_s16(int16x4_t *qcp_r, const int16x8_t *a0) /*@ With (X0 : list Z) Require UShortArray::full(a0->s, 8, X0) * UShortArray::undef_full(qcp_r->s, 4) Ensure UShortArray::full(a0@pre->s, 8, X0) * UShortArray::full(qcp_r@pre->s, 4, n_vget_high_s16(X0)) */;
void qcpo_vqmovn_s16(int8x8_t *qcp_r, const int16x8_t *a0) /*@ With (X0 : list Z) Require UShortArray::full(a0->s, 8, X0) * UCharArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UCharArray::full(qcp_r@pre->s, 8, n_vqmovn_s16(X0)) */;
void qcpo_vaddw_s8(int16x8_t *qcp_r, const int16x8_t *a0, const int8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UShortArray::full(qcp_r@pre->s, 8, n_vaddw_s8(X0, X1)) */;
void qcpo_vsubl_s8(int16x8_t *qcp_r, const int8x8_t *a0, const int8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UShortArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UShortArray::full(qcp_r@pre->s, 8, n_vsubl_s8(X0, X1)) */;
void qcpo_vdupq_n_s8(int8x16_t *qcp_r, int8_t a0) /*@ Require UCharArray::undef_full(qcp_r->s, 16) Ensure UCharArray::full(qcp_r@pre->s, 16, n_vdupq_n_s8(a0@pre)) */;
void qcpo_vdupq_n_u8(uint8x16_t *qcp_r, uint8_t a0) /*@ Require UCharArray::undef_full(qcp_r->s, 16) Ensure UCharArray::full(qcp_r@pre->s, 16, n_vdupq_n_u8(a0@pre)) */;
void qcpo_vdup_n_s8(int8x8_t *qcp_r, int8_t a0) /*@ Require UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(qcp_r@pre->s, 8, n_vdup_n_s8(a0@pre)) */;
void qcpo_vmaxq_s8(int8x16_t *qcp_r, const int8x16_t *a0, const int8x16_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 16, X0) * UCharArray::full(a1->s, 16, X1) * UCharArray::undef_full(qcp_r->s, 16) Ensure UCharArray::full(a0@pre->s, 16, X0) * UCharArray::full(a1@pre->s, 16, X1) * UCharArray::full(qcp_r@pre->s, 16, n_vmaxq_s8(X0, X1)) */;
void qcpo_vminq_s8(int8x16_t *qcp_r, const int8x16_t *a0, const int8x16_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 16, X0) * UCharArray::full(a1->s, 16, X1) * UCharArray::undef_full(qcp_r->s, 16) Ensure UCharArray::full(a0@pre->s, 16, X0) * UCharArray::full(a1@pre->s, 16, X1) * UCharArray::full(qcp_r@pre->s, 16, n_vminq_s8(X0, X1)) */;
void qcpo_vmax_s8(int8x8_t *qcp_r, const int8x8_t *a0, const int8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UCharArray::full(qcp_r@pre->s, 8, n_vmax_s8(X0, X1)) */;
void qcpo_vmin_s8(int8x8_t *qcp_r, const int8x8_t *a0, const int8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UCharArray::full(qcp_r@pre->s, 8, n_vmin_s8(X0, X1)) */;
void qcpo_vpmax_s8(int8x8_t *qcp_r, const int8x8_t *a0, const int8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UCharArray::full(qcp_r@pre->s, 8, n_vpmax_s8(X0, X1)) */;
void qcpo_vpmin_s8(int8x8_t *qcp_r, const int8x8_t *a0, const int8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UCharArray::full(qcp_r@pre->s, 8, n_vpmin_s8(X0, X1)) */;
void qcpo_vget_low_s8(int8x8_t *qcp_r, const int8x16_t *a0) /*@ With (X0 : list Z) Require UCharArray::full(a0->s, 16, X0) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 16, X0) * UCharArray::full(qcp_r@pre->s, 8, n_vget_low_s8(X0)) */;
void qcpo_vget_high_s8(int8x8_t *qcp_r, const int8x16_t *a0) /*@ With (X0 : list Z) Require UCharArray::full(a0->s, 16, X0) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 16, X0) * UCharArray::full(qcp_r@pre->s, 8, n_vget_high_s8(X0)) */;
void qcpo_vext_s8(int8x8_t *qcp_r, const int8x8_t *a0, const int8x8_t *a1, int a2) /*@ With (X0 : list Z) (X1 : list Z) Require 0 <= a2 && a2 <= 7 && UCharArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UCharArray::full(qcp_r@pre->s, 8, n_vext_s8(X0, X1, a2@pre)) */;
void qcpo_vmaxq_u8(uint8x16_t *qcp_r, const uint8x16_t *a0, const uint8x16_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 16, X0) * UCharArray::full(a1->s, 16, X1) * UCharArray::undef_full(qcp_r->s, 16) Ensure UCharArray::full(a0@pre->s, 16, X0) * UCharArray::full(a1@pre->s, 16, X1) * UCharArray::full(qcp_r@pre->s, 16, n_vmaxq_u8(X0, X1)) */;
void qcpo_vminq_u8(uint8x16_t *qcp_r, const uint8x16_t *a0, const uint8x16_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 16, X0) * UCharArray::full(a1->s, 16, X1) * UCharArray::undef_full(qcp_r->s, 16) Ensure UCharArray::full(a0@pre->s, 16, X0) * UCharArray::full(a1@pre->s, 16, X1) * UCharArray::full(qcp_r@pre->s, 16, n_vminq_u8(X0, X1)) */;
void qcpo_vmax_u8(uint8x8_t *qcp_r, const uint8x8_t *a0, const uint8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UCharArray::full(qcp_r@pre->s, 8, n_vmax_u8(X0, X1)) */;
void qcpo_vmin_u8(uint8x8_t *qcp_r, const uint8x8_t *a0, const uint8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UCharArray::full(qcp_r@pre->s, 8, n_vmin_u8(X0, X1)) */;
void qcpo_vpmax_u8(uint8x8_t *qcp_r, const uint8x8_t *a0, const uint8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UCharArray::full(qcp_r@pre->s, 8, n_vpmax_u8(X0, X1)) */;
void qcpo_vpmin_u8(uint8x8_t *qcp_r, const uint8x8_t *a0, const uint8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UCharArray::full(qcp_r@pre->s, 8, n_vpmin_u8(X0, X1)) */;
void qcpo_vget_low_u8(uint8x8_t *qcp_r, const uint8x16_t *a0) /*@ With (X0 : list Z) Require UCharArray::full(a0->s, 16, X0) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 16, X0) * UCharArray::full(qcp_r@pre->s, 8, n_vget_low_u8(X0)) */;
void qcpo_vget_high_u8(uint8x8_t *qcp_r, const uint8x16_t *a0) /*@ With (X0 : list Z) Require UCharArray::full(a0->s, 16, X0) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 16, X0) * UCharArray::full(qcp_r@pre->s, 8, n_vget_high_u8(X0)) */;
void qcpo_vext_u8(uint8x8_t *qcp_r, const uint8x8_t *a0, const uint8x8_t *a1, int a2) /*@ With (X0 : list Z) (X1 : list Z) Require 0 <= a2 && a2 <= 7 && UCharArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UCharArray::full(qcp_r@pre->s, 8, n_vext_u8(X0, X1, a2@pre)) */;
int8_t qcpo_vget_lane_s8(const int8x8_t *a0, int a1) /*@ With (X0 : list Z) Require 0 <= a1 && a1 <= 7 && UCharArray::full(a0->s, 8, X0) Ensure __return == n_vget_lane_s8(X0, a1@pre) && UCharArray::full(a0@pre->s, 8, X0) */;
uint8_t qcpo_vget_lane_u8(const uint8x8_t *a0, int a1) /*@ With (X0 : list Z) Require 0 <= a1 && a1 <= 7 && UCharArray::full(a0->s, 8, X0) Ensure __return == n_vget_lane_u8(X0, a1@pre) && UCharArray::full(a0@pre->s, 8, X0) */;
void qcpo_vcombine_s8(int8x16_t *qcp_r, const int8x8_t *a0, const int8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UCharArray::undef_full(qcp_r->s, 16) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UCharArray::full(qcp_r@pre->s, 16, n_vcombine_s8(X0, X1)) */;
void qcpo_vqtbl4q_u8(uint8x16_t *qcp_r, const uint8x16x4_t *a0, const uint8x16_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 64, X0) * UCharArray::full(a1->s, 16, X1) * UCharArray::undef_full(qcp_r->s, 16) Ensure UCharArray::full(a0@pre->s, 64, X0) * UCharArray::full(a1@pre->s, 16, X1) * UCharArray::full(qcp_r@pre->s, 16, n_vqtbl4q_u8(X0, X1)) */;
void qcpo_vreinterpret_u16_s8(uint16x4_t *qcp_r, const int8x8_t *a0) /*@ With (X0 : list Z) Require UCharArray::full(a0->s, 8, X0) * UShortArray::undef_full(qcp_r->s, 4) Ensure UCharArray::full(a0@pre->s, 8, X0) * UShortArray::full(qcp_r@pre->s, 4, n_vreinterpret_u16_s8(X0)) */;
void qcpo_vreinterpret_u32_s8(uint32x2_t *qcp_r, const int8x8_t *a0) /*@ With (X0 : list Z) Require UCharArray::full(a0->s, 8, X0) * UIntArray::undef_full(qcp_r->s, 2) Ensure UCharArray::full(a0@pre->s, 8, X0) * UIntArray::full(qcp_r@pre->s, 2, n_vreinterpret_u32_s8(X0)) */;
void qcpo_vreinterpret_u16_u8(uint16x4_t *qcp_r, const uint8x8_t *a0) /*@ With (X0 : list Z) Require UCharArray::full(a0->s, 8, X0) * UShortArray::undef_full(qcp_r->s, 4) Ensure UCharArray::full(a0@pre->s, 8, X0) * UShortArray::full(qcp_r@pre->s, 4, n_vreinterpret_u16_u8(X0)) */;
void qcpo_vreinterpret_u32_u8(uint32x2_t *qcp_r, const uint8x8_t *a0) /*@ With (X0 : list Z) Require UCharArray::full(a0->s, 8, X0) * UIntArray::undef_full(qcp_r->s, 2) Ensure UCharArray::full(a0@pre->s, 8, X0) * UIntArray::full(qcp_r@pre->s, 2, n_vreinterpret_u32_u8(X0)) */;
void qcpo_vshrq_n_s32(int32x4_t *qcp_r, const int32x4_t *a0, int a1) /*@ With (X0 : list Z) Require 1 <= a1 && a1 <= 32 && UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vshrq_n_s32(X0, a1@pre)) */;
void qcpo_vmlal_lane_s16(int32x4_t *qcp_r, const int32x4_t *a0, const int16x4_t *a1, const int16x4_t *a2, int a3) /*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z) Require 0 <= a3 && a3 <= 3 && UIntArray::full(a0->s, 4, X0) * UShortArray::full(a1->s, 4, X1) * UShortArray::full(a2->s, 4, X2) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UShortArray::full(a1@pre->s, 4, X1) * UShortArray::full(a2@pre->s, 4, X2) * UIntArray::full(qcp_r@pre->s, 4, n_vmlal_lane_s16(X0, X1, X2, a3@pre)) */;
void qcpo_vmovl_s8(int16x8_t *qcp_r, const int8x8_t *a0) /*@ With (X0 : list Z) Require UCharArray::full(a0->s, 8, X0) * UShortArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UShortArray::full(qcp_r@pre->s, 8, n_vmovl_s8(X0)) */;
void qcpo_vshl_n_s8(int8x8_t *qcp_r, const int8x8_t *a0, int a1) /*@ With (X0 : list Z) Require 0 <= a1 && a1 <= 7 && UCharArray::full(a0->s, 8, X0) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(qcp_r@pre->s, 8, n_vshl_n_s8(X0, a1@pre)) */;
void qcpo_vand_s8(int8x8_t *qcp_r, const int8x8_t *a0, const int8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UCharArray::full(qcp_r@pre->s, 8, n_vand_s8(X0, X1)) */;
void qcpo_vmov_n_s8(int8x8_t *qcp_r, int8_t a0) /*@ Require UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(qcp_r@pre->s, 8, n_vmov_n_s8(a0@pre)) */;
void qcpo_vdupq_lane_f32(float32x4_t *qcp_r, const float32x2_t *a0, int a1) /*@ With (X0 : list Z) Require 0 <= a1 && a1 <= 1 && UIntArray::full(a0->s, 2, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 2, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vdupq_lane_f32(X0, a1@pre)) */;
void qcpo_vmovq_n_f32(float32x4_t *qcp_r, float a0) /*@ Require UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(qcp_r@pre->s, 4, n_vmovq_n_f32(a0@pre)) */;
void qcpo_vfmaq_laneq_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1, const float32x4_t *a2, int a3) /*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z) Require 0 <= a3 && a3 <= 3 && UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::full(a2->s, 4, X2) * UIntArray::undef_full(qcp_r->s, 4) Ensure exists (R : list Z), n_vfmaq_laneq_f32_rel(X0, X1, X2, a3@pre, R) && UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(a2@pre->s, 4, X2) * UIntArray::full(qcp_r@pre->s, 4, R) */;
void qcpo_vzip1q_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vzip1q_f32(X0, X1)) */;
void qcpo_vzip2q_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vzip2q_f32(X0, X1)) */;
void qcpo_vdupq_n_u32(uint32x4_t *qcp_r, uint32_t a0) /*@ Require UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(qcp_r@pre->s, 4, n_vdupq_n_u32(a0@pre)) */;
void qcpo_vaddq_u32(uint32x4_t *qcp_r, const uint32x4_t *a0, const uint32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vaddq_u32(X0, X1)) */;
void qcpo_vcgtq_f32(uint32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vcgtq_f32(X0, X1)) */;
void qcpo_vbslq_u32(uint32x4_t *qcp_r, const uint32x4_t *a0, const uint32x4_t *a1, const uint32x4_t *a2) /*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::full(a2->s, 4, X2) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(a2@pre->s, 4, X2) * UIntArray::full(qcp_r@pre->s, 4, n_vbslq_u32(X0, X1, X2)) */;
void qcpo_vget_low_u32(uint32x2_t *qcp_r, const uint32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 2) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 2, n_vget_low_u32(X0)) */;
void qcpo_vget_high_u32(uint32x2_t *qcp_r, const uint32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 2) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 2, n_vget_high_u32(X0)) */;
void qcpo_vld1q_f32(float32x4_t *qcp_r, const float *p) /*@ With (base : Z) (n : Z) (idx : Z) (S : list (option fp32)) Require 0 <= idx && idx + 4 <= n && p == pointer_offset(base, idx, float) && FloatArray::mixed_full(base, n, S) * UIntArray::undef_full(qcp_r->s, 4) Ensure exists (R : list Z), n_vld1q_f32_mix_rel(idx, S, R) && FloatArray::mixed_full(base, n, S) * UIntArray::full(qcp_r@pre->s, 4, R) */;
void qcpo_vld1_f32(float32x2_t *qcp_r, const float *p) /*@ With (base : Z) (n : Z) (idx : Z) (L : list fp32) Require 0 <= idx && idx + 2 <= n && p == pointer_offset(base, idx, float) && FloatArray::full(base, n, L) * UIntArray::undef_full(qcp_r->s, 2) Ensure FloatArray::full(base, n, L) * UIntArray::full(qcp_r@pre->s, 2, n_vld1_f32(win_get(idx, 2, L))) */;
void qcpo_vld1q_dup_f32(float32x4_t *qcp_r, const float *p) /*@ With (base : Z) (n : Z) (idx : Z) (L : list fp32) Require 0 <= idx && idx + 1 <= n && p == pointer_offset(base, idx, float) && FloatArray::full(base, n, L) * UIntArray::undef_full(qcp_r->s, 4) Ensure FloatArray::full(base, n, L) * UIntArray::full(qcp_r@pre->s, 4, n_vld1q_dup_f32(win_get(idx, 1, L))) */;
void qcpo_vld1_dup_f32(float32x2_t *qcp_r, const float *p) /*@ With (base : Z) (n : Z) (idx : Z) (L : list fp32) Require 0 <= idx && idx + 1 <= n && p == pointer_offset(base, idx, float) && FloatArray::full(base, n, L) * UIntArray::undef_full(qcp_r->s, 2) Ensure FloatArray::full(base, n, L) * UIntArray::full(qcp_r@pre->s, 2, n_vld1_dup_f32(win_get(idx, 1, L))) */;
void qcpo_vld1q_s8(int8x16_t *qcp_r, const int8_t *p) /*@ With (base : Z) (n : Z) (idx : Z) (L : list Z) Require 0 <= idx && idx + 16 <= n && p == pointer_offset(base, idx, char) && CharArray::full(base, n, L) * UCharArray::undef_full(qcp_r->s, 16) Ensure CharArray::full(base, n, L) * UCharArray::full(qcp_r@pre->s, 16, n_vld1q_s8(win_get(idx, 16, L))) */;
void qcpo_vld1q_u8(uint8x16_t *qcp_r, const uint8_t *p) /*@ With (base : Z) (n : Z) (idx : Z) (L : list Z) Require 0 <= idx && idx + 16 <= n && p == pointer_offset(base, idx, unsigned char) && UCharArray::full(base, n, L) * UCharArray::undef_full(qcp_r->s, 16) Ensure UCharArray::full(base, n, L) * UCharArray::full(qcp_r@pre->s, 16, n_vld1q_u8(win_get(idx, 16, L))) */;
void qcpo_vld1q_s32(int32x4_t *qcp_r, const int32_t *p) /*@ With (base : Z) (n : Z) (idx : Z) (L : list Z) Require 0 <= idx && idx + 4 <= n && p == pointer_offset(base, idx, int) && IntArray::full(base, n, L) * UIntArray::undef_full(qcp_r->s, 4) Ensure IntArray::full(base, n, L) * UIntArray::full(qcp_r@pre->s, 4, n_vld1q_s32(win_get(idx, 4, L))) */;
void qcpo_vld1q_dup_s32(int32x4_t *qcp_r, const int32_t *p) /*@ With (base : Z) (n : Z) (idx : Z) (L : list Z) Require 0 <= idx && idx + 1 <= n && p == pointer_offset(base, idx, int) && IntArray::full(base, n, L) * UIntArray::undef_full(qcp_r->s, 4) Ensure IntArray::full(base, n, L) * UIntArray::full(qcp_r@pre->s, 4, n_vld1q_dup_s32(win_get(idx, 1, L))) */;
void qcpo_vld1_s8(int8x8_t *qcp_r, const int8_t *p) /*@ With (base : Z) (n : Z) (idx : Z) (L : list Z) Require 0 <= idx && idx + 8 <= n && p == pointer_offset(base, idx, char) && CharArray::full(base, n, L) * UCharArray::undef_full(qcp_r->s, 8) Ensure CharArray::full(base, n, L) * UCharArray::full(qcp_r@pre->s, 8, n_vld1_s8(win_get(idx, 8, L))) */;
void qcpo_vld1_u8(uint8x8_t *qcp_r, const uint8_t *p) /*@ With (base : Z) (n : Z) (idx : Z) (L : list Z) Require 0 <= idx && idx + 8 <= n && p == pointer_offset(base, idx, unsigned char) && UCharArray::full(base, n, L) * UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(base, n, L) * UCharArray::full(qcp_r@pre->s, 8, n_vld1_u8(win_get(idx, 8, L))) */;
void qcpo_vst1q_f32(float *p, const float32x4_t *a) /*@ With (m : Z) (V : list Z) Require 4 <= m && FloatArray::undef_full(p, m) * UIntArray::full(a->s, 4, V) Ensure FloatArray::full(p@pre, 4, n_vst1q_f32(V)) * FloatArray::undef_full(pointer_offset(p@pre, 4, float), m - 4) * UIntArray::full(a@pre->s, 4, V) */;
void qcpo_vld1q_lane_f32(float32x4_t *qcp_r, const float *p, const float32x4_t *src, int lane) /*@ With (base : Z) (n : Z) (idx : Z) (L : list fp32) (X : list Z) Require 0 <= lane && lane <= 3 && 0 <= idx && idx + 1 <= n && p == pointer_offset(base, idx, float) && FloatArray::full(base, n, L) * UIntArray::full(src->s, 4, X) * UIntArray::undef_full(qcp_r->s, 4) Ensure FloatArray::full(base, n, L) * UIntArray::full(src@pre->s, 4, X) * UIntArray::full(qcp_r@pre->s, 4, n_vld1q_lane_f32(win_get(idx, 1, L), X, lane@pre)) */;
void qcpo_vld1q_u32(uint32x4_t *qcp_r, const uint32_t *p) /*@ With (base : Z) (n : Z) (idx : Z) (S : list (option Z)) Require 0 <= idx && idx + 4 <= n && p == pointer_offset(base, idx, unsigned int) && UIntArray::mixed_full(base, n, S) * UIntArray::undef_full(qcp_r->s, 4) Ensure exists (R : list Z), n_vld1q_u32_mix_rel(idx, S, R) && UIntArray::mixed_full(base, n, S) * UIntArray::full(qcp_r@pre->s, 4, R) */;
void qcpo_vst1q_u32(uint32_t *p, const uint32x4_t *a) /*@ With (m : Z) (V : list Z) Require 4 <= m && UIntArray::undef_full(p, m) * UIntArray::full(a->s, 4, V) Ensure UIntArray::full(p@pre, 4, n_vst1q_u32(V)) * UIntArray::undef_full(pointer_offset(p@pre, 4, unsigned int), m - 4) * UIntArray::full(a@pre->s, 4, V) */;
void qcpo_vst1_u32(uint32_t *p, const uint32x2_t *a) /*@ With (m : Z) (V : list Z) Require 2 <= m && UIntArray::undef_full(p, m) * UIntArray::full(a->s, 2, V) Ensure UIntArray::full(p@pre, 2, n_vst1_u32(V)) * UIntArray::undef_full(pointer_offset(p@pre, 2, unsigned int), m - 2) * UIntArray::full(a@pre->s, 2, V) */;
void qcpo_vst1q_lane_f32(float *p, const float32x4_t *a, int imm) /*@ With (m : Z) (V : list Z) Require 0 <= imm && imm < 4 && 1 <= m && FloatArray::undef_full(p, m) * UIntArray::full(a->s, 4, V) Ensure FloatArray::full(p@pre, 1, n_vst1q_lane_f32(V, imm@pre)) * FloatArray::undef_full(pointer_offset(p@pre, 1, float), m - 1) * UIntArray::full(a@pre->s, 4, V) */;
void qcpo_vst1_f32(float *p, const float32x2_t *a) /*@ With (m : Z) (V : list Z) Require 2 <= m && FloatArray::undef_full(p, m) * UIntArray::full(a->s, 2, V) Ensure FloatArray::full(p@pre, 2, n_vst1_f32(V)) * FloatArray::undef_full(pointer_offset(p@pre, 2, float), m - 2) * UIntArray::full(a@pre->s, 2, V) */;
void qcpo_vst1q_s8(int8_t *p, const int8x16_t *a) /*@ With (m : Z) (V : list Z) Require 16 <= m && CharArray::undef_full(p, m) * UCharArray::full(a->s, 16, V) Ensure CharArray::full(p@pre, 16, n_vst1q_s8(V)) * CharArray::undef_full(pointer_offset(p@pre, 16, char), m - 16) * UCharArray::full(a@pre->s, 16, V) */;
void qcpo_vst1q_u8(uint8_t *p, const uint8x16_t *a) /*@ With (m : Z) (V : list Z) Require 16 <= m && UCharArray::undef_full(p, m) * UCharArray::full(a->s, 16, V) Ensure UCharArray::full(p@pre, 16, n_vst1q_u8(V)) * UCharArray::undef_full(pointer_offset(p@pre, 16, unsigned char), m - 16) * UCharArray::full(a@pre->s, 16, V) */;
void qcpo_vst1_s8(int8_t *p, const int8x8_t *a) /*@ With (m : Z) (V : list Z) Require 8 <= m && CharArray::undef_full(p, m) * UCharArray::full(a->s, 8, V) Ensure CharArray::full(p@pre, 8, n_vst1_s8(V)) * CharArray::undef_full(pointer_offset(p@pre, 8, char), m - 8) * UCharArray::full(a@pre->s, 8, V) */;
void qcpo_vst1_u8(uint8_t *p, const uint8x8_t *a) /*@ With (m : Z) (V : list Z) Require 8 <= m && UCharArray::undef_full(p, m) * UCharArray::full(a->s, 8, V) Ensure UCharArray::full(p@pre, 8, n_vst1_u8(V)) * UCharArray::undef_full(pointer_offset(p@pre, 8, unsigned char), m - 8) * UCharArray::full(a@pre->s, 8, V) */;
void qcpo_vst1_lane_f32(float *p, const float32x2_t *a, int imm) /*@ With (m : Z) (V : list Z) Require 0 <= imm && imm < 2 && 1 <= m && FloatArray::undef_full(p, m) * UIntArray::full(a->s, 2, V) Ensure FloatArray::full(p@pre, 1, n_vst1_lane_f32(V, imm@pre)) * FloatArray::undef_full(pointer_offset(p@pre, 1, float), m - 1) * UIntArray::full(a@pre->s, 2, V) */;
void qcpo_vst1_lane_s8(int8_t *p, const int8x8_t *a, int imm) /*@ With (m : Z) (V : list Z) Require 0 <= imm && imm < 8 && 1 <= m && CharArray::undef_full(p, m) * UCharArray::full(a->s, 8, V) Ensure CharArray::full(p@pre, 1, n_vst1_lane_s8(V, imm@pre)) * CharArray::undef_full(pointer_offset(p@pre, 1, char), m - 1) * UCharArray::full(a@pre->s, 8, V) */;
void qcpo_vst1_lane_u8(uint8_t *p, const uint8x8_t *a, int imm) /*@ With (m : Z) (V : list Z) Require 0 <= imm && imm < 8 && 1 <= m && UCharArray::undef_full(p, m) * UCharArray::full(a->s, 8, V) Ensure UCharArray::full(p@pre, 1, n_vst1_lane_u8(V, imm@pre)) * UCharArray::undef_full(pointer_offset(p@pre, 1, unsigned char), m - 1) * UCharArray::full(a@pre->s, 8, V) */;
void qcpo_vst1_lane_u16(void *p, const uint16x4_t *a, int imm) /*@ With (m : Z) (V : list Z) Require 0 <= imm && imm < 4 && 2 <= m && UCharArray::undef_full(p, m) * UShortArray::full(a->s, 4, V) Ensure UCharArray::full(p@pre, 2, n_vst1_lane_u16(V, imm@pre)) * UCharArray::undef_full(pointer_offset(p@pre, 2, unsigned char), m - 2) * UShortArray::full(a@pre->s, 4, V) */;
void qcpo_vst1_lane_u32(void *p, const uint32x2_t *a, int imm) /*@ With (m : Z) (V : list Z) Require 0 <= imm && imm < 2 && 4 <= m && UCharArray::undef_full(p, m) * UIntArray::full(a->s, 2, V) Ensure UCharArray::full(p@pre, 4, n_vst1_lane_u32(V, imm@pre)) * UCharArray::undef_full(pointer_offset(p@pre, 4, unsigned char), m - 4) * UIntArray::full(a@pre->s, 2, V) */;
void qcpo_vst1_lane_u16_sb(void *p, const uint16x4_t *a, int imm) /*@ With (m : Z) (V : list Z) Require 0 <= imm && imm < 4 && 2 <= m && CharArray::undef_full(p, m) * UShortArray::full(a->s, 4, V) Ensure CharArray::full(p@pre, 2, n_vst1_lane_u16_sb(V, imm@pre)) * CharArray::undef_full(pointer_offset(p@pre, 2, char), m - 2) * UShortArray::full(a@pre->s, 4, V) */;
void qcpo_vst1_lane_u32_sb(void *p, const uint32x2_t *a, int imm) /*@ With (m : Z) (V : list Z) Require 0 <= imm && imm < 2 && 4 <= m && CharArray::undef_full(p, m) * UIntArray::full(a->s, 2, V) Ensure CharArray::full(p@pre, 4, n_vst1_lane_u32_sb(V, imm@pre)) * CharArray::undef_full(pointer_offset(p@pre, 4, char), m - 4) * UIntArray::full(a@pre->s, 2, V) */;
void qcpo_vandq_u32(uint32x4_t *qcp_r, const uint32x4_t *a0, const uint32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vandq_u32(X0, X1)) */;
void qcpo_vextq_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1, int a2) /*@ With (X0 : list Z) (X1 : list Z) Require 0 <= a2 && a2 <= 3 && UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vextq_f32(X0, X1, a2@pre)) */;
void qcpo_vextq_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1, int a2) /*@ same With (X0 : list Z) Require a0 == a1 && 0 <= a2 && a2 <= 3 && UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vextq_f32(X0, X0, a2@pre)) */;
void qcpo_vfmaq_lane_f32(float32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1, const float32x2_t *a2, int a3) /*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z) Require 0 <= a3 && a3 <= 1 && UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::full(a2->s, 2, X2) * UIntArray::undef_full(qcp_r->s, 4) Ensure exists (R : list Z), n_vfmaq_lane_f32_rel(X0, X1, X2, a3@pre, R) && UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(a2@pre->s, 2, X2) * UIntArray::full(qcp_r@pre->s, 4, R) */;
void qcpo_vmovq_n_s16(int16x8_t *qcp_r, int16_t a0) /*@ Require UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(qcp_r@pre->s, 8, n_vmovq_n_s16(a0@pre)) */;
void qcpo_vaddw_s16(int32x4_t *qcp_r, const int32x4_t *a0, const int16x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UShortArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UShortArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vaddw_s16(X0, X1)) */;
void qcpo_vaddq_s32(int32x4_t *qcp_r, const int32x4_t *a0, const int32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vaddq_s32(X0, X1)) */;
void qcpo_vadd_s32(int32x2_t *qcp_r, const int32x2_t *a0, const int32x2_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 2, X0) * UIntArray::full(a1->s, 2, X1) * UIntArray::undef_full(qcp_r->s, 2) Ensure UIntArray::full(a0@pre->s, 2, X0) * UIntArray::full(a1@pre->s, 2, X1) * UIntArray::full(qcp_r@pre->s, 2, n_vadd_s32(X0, X1)) */;
void qcpo_vadd_u32(uint32x2_t *qcp_r, const uint32x2_t *a0, const uint32x2_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 2, X0) * UIntArray::full(a1->s, 2, X1) * UIntArray::undef_full(qcp_r->s, 2) Ensure UIntArray::full(a0@pre->s, 2, X0) * UIntArray::full(a1@pre->s, 2, X1) * UIntArray::full(qcp_r@pre->s, 2, n_vadd_u32(X0, X1)) */;
void qcpo_vget_low_s32(int32x2_t *qcp_r, const int32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 2) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 2, n_vget_low_s32(X0)) */;
void qcpo_vextq_s32(int32x4_t *qcp_r, const int32x4_t *a0, const int32x4_t *a1, int a2) /*@ With (X0 : list Z) (X1 : list Z) Require 0 <= a2 && a2 <= 3 && UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vextq_s32(X0, X1, a2@pre)) */;
void qcpo_vextq_s32(int32x4_t *qcp_r, const int32x4_t *a0, const int32x4_t *a1, int a2) /*@ same With (X0 : list Z) Require a0 == a1 && 0 <= a2 && a2 <= 3 && UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vextq_s32(X0, X0, a2@pre)) */;
void qcpo_vextq_u32(uint32x4_t *qcp_r, const uint32x4_t *a0, const uint32x4_t *a1, int a2) /*@ With (X0 : list Z) (X1 : list Z) Require 0 <= a2 && a2 <= 3 && UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vextq_u32(X0, X1, a2@pre)) */;
void qcpo_vextq_u32(uint32x4_t *qcp_r, const uint32x4_t *a0, const uint32x4_t *a1, int a2) /*@ same With (X0 : list Z) Require a0 == a1 && 0 <= a2 && a2 <= 3 && UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 4, n_vextq_u32(X0, X0, a2@pre)) */;
int32_t qcpo_vgetq_lane_s32(const int32x4_t *a0, int a1) /*@ With (X0 : list Z) Require 0 <= a1 && a1 <= 3 && UIntArray::full(a0->s, 4, X0) Ensure __return == n_vgetq_lane_s32(X0, a1@pre) && UIntArray::full(a0@pre->s, 4, X0) */;
uint32_t qcpo_vgetq_lane_u32(const uint32x4_t *a0, int a1) /*@ With (X0 : list Z) Require 0 <= a1 && a1 <= 3 && UIntArray::full(a0->s, 4, X0) Ensure __return == n_vgetq_lane_u32(X0, a1@pre) && UIntArray::full(a0@pre->s, 4, X0) */;
void qcpo_vaddw_u16(uint32x4_t *qcp_r, const uint32x4_t *a0, const uint16x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UShortArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UShortArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vaddw_u16(X0, X1)) */;
void qcpo_vaddw_u8(uint16x8_t *qcp_r, const uint16x8_t *a0, const uint8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UShortArray::full(qcp_r@pre->s, 8, n_vaddw_u8(X0, X1)) */;
void qcpo_vget_low_u16(uint16x4_t *qcp_r, const uint16x8_t *a0) /*@ With (X0 : list Z) Require UShortArray::full(a0->s, 8, X0) * UShortArray::undef_full(qcp_r->s, 4) Ensure UShortArray::full(a0@pre->s, 8, X0) * UShortArray::full(qcp_r@pre->s, 4, n_vget_low_u16(X0)) */;
void qcpo_vget_high_u16(uint16x4_t *qcp_r, const uint16x8_t *a0) /*@ With (X0 : list Z) Require UShortArray::full(a0->s, 8, X0) * UShortArray::undef_full(qcp_r->s, 4) Ensure UShortArray::full(a0@pre->s, 8, X0) * UShortArray::full(qcp_r@pre->s, 4, n_vget_high_u16(X0)) */;
void qcpo_vmovq_n_u16(uint16x8_t *qcp_r, uint16_t a0) /*@ Require UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(qcp_r@pre->s, 8, n_vmovq_n_u16(a0@pre)) */;
void qcpo_vdupq_n_u16(uint16x8_t *qcp_r, uint16_t a0) /*@ Require UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(qcp_r@pre->s, 8, n_vdupq_n_u16(a0@pre)) */;
void qcpo_vmov_n_u32(uint32x2_t *qcp_r, uint32_t a0) /*@ Require UIntArray::undef_full(qcp_r->s, 2) Ensure UIntArray::full(qcp_r@pre->s, 2, n_vmov_n_u32(a0@pre)) */;
void qcpo_vdup_n_u32(uint32x2_t *qcp_r, uint32_t a0) /*@ Require UIntArray::undef_full(qcp_r->s, 2) Ensure UIntArray::full(qcp_r@pre->s, 2, n_vdup_n_u32(a0@pre)) */;
void qcpo_vzip_u32(uint32x2x2_t *qcp_r, const uint32x2_t *a0, const uint32x2_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 2, X0) * UIntArray::full(a1->s, 2, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 2, X0) * UIntArray::full(a1@pre->s, 2, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vzip_u32(X0, X1)) */;
void qcpo_vadd_u16(uint16x4_t *qcp_r, const uint16x4_t *a0, const uint16x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 4, X0) * UShortArray::full(a1->s, 4, X1) * UShortArray::undef_full(qcp_r->s, 4) Ensure UShortArray::full(a0@pre->s, 4, X0) * UShortArray::full(a1@pre->s, 4, X1) * UShortArray::full(qcp_r@pre->s, 4, n_vadd_u16(X0, X1)) */;
void qcpo_vand_u16(uint16x4_t *qcp_r, const uint16x4_t *a0, const uint16x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 4, X0) * UShortArray::full(a1->s, 4, X1) * UShortArray::undef_full(qcp_r->s, 4) Ensure UShortArray::full(a0@pre->s, 4, X0) * UShortArray::full(a1@pre->s, 4, X1) * UShortArray::full(qcp_r@pre->s, 4, n_vand_u16(X0, X1)) */;
void qcpo_vorr_u16(uint16x4_t *qcp_r, const uint16x4_t *a0, const uint16x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 4, X0) * UShortArray::full(a1->s, 4, X1) * UShortArray::undef_full(qcp_r->s, 4) Ensure UShortArray::full(a0@pre->s, 4, X0) * UShortArray::full(a1@pre->s, 4, X1) * UShortArray::full(qcp_r@pre->s, 4, n_vorr_u16(X0, X1)) */;
void qcpo_vbsl_u16(uint16x4_t *qcp_r, const uint16x4_t *a0, const uint16x4_t *a1, const uint16x4_t *a2) /*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z) Require UShortArray::full(a0->s, 4, X0) * UShortArray::full(a1->s, 4, X1) * UShortArray::full(a2->s, 4, X2) * UShortArray::undef_full(qcp_r->s, 4) Ensure UShortArray::full(a0@pre->s, 4, X0) * UShortArray::full(a1@pre->s, 4, X1) * UShortArray::full(a2@pre->s, 4, X2) * UShortArray::full(qcp_r@pre->s, 4, n_vbsl_u16(X0, X1, X2)) */;
void qcpo_vaddq_u16(uint16x8_t *qcp_r, const uint16x8_t *a0, const uint16x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 8, X0) * UShortArray::full(a1->s, 8, X1) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UShortArray::full(a1@pre->s, 8, X1) * UShortArray::full(qcp_r@pre->s, 8, n_vaddq_u16(X0, X1)) */;
void qcpo_vandq_u16(uint16x8_t *qcp_r, const uint16x8_t *a0, const uint16x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 8, X0) * UShortArray::full(a1->s, 8, X1) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UShortArray::full(a1@pre->s, 8, X1) * UShortArray::full(qcp_r@pre->s, 8, n_vandq_u16(X0, X1)) */;
void qcpo_vorrq_u16(uint16x8_t *qcp_r, const uint16x8_t *a0, const uint16x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 8, X0) * UShortArray::full(a1->s, 8, X1) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UShortArray::full(a1@pre->s, 8, X1) * UShortArray::full(qcp_r@pre->s, 8, n_vorrq_u16(X0, X1)) */;
void qcpo_vbslq_u16(uint16x8_t *qcp_r, const uint16x8_t *a0, const uint16x8_t *a1, const uint16x8_t *a2) /*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z) Require UShortArray::full(a0->s, 8, X0) * UShortArray::full(a1->s, 8, X1) * UShortArray::full(a2->s, 8, X2) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UShortArray::full(a1@pre->s, 8, X1) * UShortArray::full(a2@pre->s, 8, X2) * UShortArray::full(qcp_r@pre->s, 8, n_vbslq_u16(X0, X1, X2)) */;
void qcpo_vcgtq_u32(uint32x4_t *qcp_r, const uint32x4_t *a0, const uint32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vcgtq_u32(X0, X1)) */;
void qcpo_vcombine_u16(uint16x8_t *qcp_r, const uint16x4_t *a0, const uint16x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 4, X0) * UShortArray::full(a1->s, 4, X1) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 4, X0) * UShortArray::full(a1@pre->s, 4, X1) * UShortArray::full(qcp_r@pre->s, 8, n_vcombine_u16(X0, X1)) */;
void qcpo_vcombine_u16(uint16x8_t *qcp_r, const uint16x4_t *a0, const uint16x4_t *a1) /*@ same With (X0 : list Z) Require a0 == a1 && UShortArray::full(a0->s, 4, X0) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 4, X0) * UShortArray::full(qcp_r@pre->s, 8, n_vcombine_u16(X0, X0)) */;
void qcpo_vext_u16(uint16x4_t *qcp_r, const uint16x4_t *a0, const uint16x4_t *a1, int a2) /*@ With (X0 : list Z) (X1 : list Z) Require 0 <= a2 && a2 <= 3 && UShortArray::full(a0->s, 4, X0) * UShortArray::full(a1->s, 4, X1) * UShortArray::undef_full(qcp_r->s, 4) Ensure UShortArray::full(a0@pre->s, 4, X0) * UShortArray::full(a1@pre->s, 4, X1) * UShortArray::full(qcp_r@pre->s, 4, n_vext_u16(X0, X1, a2@pre)) */;
void qcpo_vext_u16(uint16x4_t *qcp_r, const uint16x4_t *a0, const uint16x4_t *a1, int a2) /*@ same With (X0 : list Z) Require a0 == a1 && 0 <= a2 && a2 <= 3 && UShortArray::full(a0->s, 4, X0) * UShortArray::undef_full(qcp_r->s, 4) Ensure UShortArray::full(a0@pre->s, 4, X0) * UShortArray::full(qcp_r@pre->s, 4, n_vext_u16(X0, X0, a2@pre)) */;
void qcpo_vmaxq_u32(uint32x4_t *qcp_r, const uint32x4_t *a0, const uint32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vmaxq_u32(X0, X1)) */;
void qcpo_vmovn_u32(uint16x4_t *qcp_r, const uint32x4_t *a0) /*@ With (X0 : list Z) Require UIntArray::full(a0->s, 4, X0) * UShortArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UShortArray::full(qcp_r@pre->s, 4, n_vmovn_u32(X0)) */;
void qcpo_vreinterpret_u32_u16(uint32x2_t *qcp_r, const uint16x4_t *a0) /*@ With (X0 : list Z) Require UShortArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 2) Ensure UShortArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 2, n_vreinterpret_u32_u16(X0)) */;
void qcpo_vshrn_n_u32(uint16x4_t *qcp_r, const uint32x4_t *a0, int a1) /*@ With (X0 : list Z) Require 1 <= a1 && a1 <= 16 && UIntArray::full(a0->s, 4, X0) * UShortArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UShortArray::full(qcp_r@pre->s, 4, n_vshrn_n_u32(X0, a1@pre)) */;
void qcpo_vdup_n_u8(uint8x8_t *qcp_r, uint8_t a0) /*@ Require UCharArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(qcp_r@pre->s, 8, n_vdup_n_u8(a0@pre)) */;
void qcpo_vsubl_u8(uint16x8_t *qcp_r, const uint8x8_t *a0, const uint8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UCharArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UShortArray::undef_full(qcp_r->s, 8) Ensure UCharArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UShortArray::full(qcp_r@pre->s, 8, n_vsubl_u8(X0, X1)) */;
void qcpo_vreinterpretq_s16_u16(int16x8_t *qcp_r, const uint16x8_t *a0) /*@ With (X0 : list Z) Require UShortArray::full(a0->s, 8, X0) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UShortArray::full(qcp_r@pre->s, 8, n_vreinterpretq_s16_u16(X0)) */;
void qcpo_vqmovun_s16(uint8x8_t *qcp_r, const int16x8_t *a0) /*@ With (X0 : list Z) Require UShortArray::full(a0->s, 8, X0) * UCharArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UCharArray::full(qcp_r@pre->s, 8, n_vqmovun_s16(X0)) */;
void qcpo_vcaltq_f32(uint32x4_t *qcp_r, const float32x4_t *a0, const float32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vcaltq_f32(X0, X1)) */;
void qcpo_vmovq_n_u32(uint32x4_t *qcp_r, uint32_t a0) /*@ Require UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(qcp_r@pre->s, 4, n_vmovq_n_u32(a0@pre)) */;
void qcpo_vorrq_u32(uint32x4_t *qcp_r, const uint32x4_t *a0, const uint32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vorrq_u32(X0, X1)) */;
void qcpo_vbslq_s16(int16x8_t *qcp_r, const uint16x8_t *a0, const int16x8_t *a1, const int16x8_t *a2) /*@ With (X0 : list Z) (X1 : list Z) (X2 : list Z) Require UShortArray::full(a0->s, 8, X0) * UShortArray::full(a1->s, 8, X1) * UShortArray::full(a2->s, 8, X2) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UShortArray::full(a1@pre->s, 8, X1) * UShortArray::full(a2@pre->s, 8, X2) * UShortArray::full(qcp_r@pre->s, 8, n_vbslq_s16(X0, X1, X2)) */;
void qcpo_vcltq_s16(uint16x8_t *qcp_r, const int16x8_t *a0, const int16x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 8, X0) * UShortArray::full(a1->s, 8, X1) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UShortArray::full(a1@pre->s, 8, X1) * UShortArray::full(qcp_r@pre->s, 8, n_vcltq_s16(X0, X1)) */;
void qcpo_vqrdmulhq_s16(int16x8_t *qcp_r, const int16x8_t *a0, const int16x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 8, X0) * UShortArray::full(a1->s, 8, X1) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UShortArray::full(a1@pre->s, 8, X1) * UShortArray::full(qcp_r@pre->s, 8, n_vqrdmulhq_s16(X0, X1)) */;
void qcpo_vshlq_n_s16(int16x8_t *qcp_r, const int16x8_t *a0, int a1) /*@ With (X0 : list Z) Require 0 <= a1 && a1 <= 15 && UShortArray::full(a0->s, 8, X0) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UShortArray::full(qcp_r@pre->s, 8, n_vshlq_n_s16(X0, a1@pre)) */;
void qcpo_vsubw_s8(int16x8_t *qcp_r, const int16x8_t *a0, const int8x8_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 8, X0) * UCharArray::full(a1->s, 8, X1) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 8, X0) * UCharArray::full(a1@pre->s, 8, X1) * UShortArray::full(qcp_r@pre->s, 8, n_vsubw_s8(X0, X1)) */;
void qcpo_vmull_s16(int32x4_t *qcp_r, const int16x4_t *a0, const int16x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 4, X0) * UShortArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UShortArray::full(a0@pre->s, 4, X0) * UShortArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vmull_s16(X0, X1)) */;
void qcpo_vqsubq_s32(int32x4_t *qcp_r, const int32x4_t *a0, const int32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UIntArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UIntArray::full(qcp_r@pre->s, 4, n_vqsubq_s32(X0, X1)) */;
void qcpo_vqmovn_high_s32(int16x8_t *qcp_r, const int16x4_t *a0, const int32x4_t *a1) /*@ With (X0 : list Z) (X1 : list Z) Require UShortArray::full(a0->s, 4, X0) * UIntArray::full(a1->s, 4, X1) * UShortArray::undef_full(qcp_r->s, 8) Ensure UShortArray::full(a0@pre->s, 4, X0) * UIntArray::full(a1@pre->s, 4, X1) * UShortArray::full(qcp_r@pre->s, 8, n_vqmovn_high_s32(X0, X1)) */;
void qcpo_vld1_s32(int32x2_t *qcp_r, const int32_t *p) /*@ With (base : Z) (n : Z) (idx : Z) (L : list Z) Require 0 <= idx && idx + 2 <= n && p == pointer_offset(base, idx, int) && IntArray::full(base, n, L) * UIntArray::undef_full(qcp_r->s, 2) Ensure IntArray::full(base, n, L) * UIntArray::full(qcp_r@pre->s, 2, n_vld1_s32(win_get(idx, 2, L))) */;
void qcpo_vld1_u32(uint32x2_t *qcp_r, const uint32_t *p) /*@ With (base : Z) (n : Z) (idx : Z) (L : list Z) Require 0 <= idx && idx + 2 <= n && p == pointer_offset(base, idx, unsigned int) && UIntArray::full(base, n, L) * UIntArray::undef_full(qcp_r->s, 2) Ensure UIntArray::full(base, n, L) * UIntArray::full(qcp_r@pre->s, 2, n_vld1_u32(win_get(idx, 2, L))) */;
void qcpo_vst1_s32(int32_t *p, const int32x2_t *a) /*@ With (m : Z) (V : list Z) Require 2 <= m && IntArray::undef_full(p, m) * UIntArray::full(a->s, 2, V) Ensure IntArray::full(p@pre, 2, n_vst1_s32(V)) * IntArray::undef_full(pointer_offset(p@pre, 2, int), m - 2) * UIntArray::full(a@pre->s, 2, V) */;
void qcpo_vst1q_s32(int32_t *p, const int32x4_t *a) /*@ With (m : Z) (V : list Z) Require 4 <= m && IntArray::undef_full(p, m) * UIntArray::full(a->s, 4, V) Ensure IntArray::full(p@pre, 4, n_vst1q_s32(V)) * IntArray::undef_full(pointer_offset(p@pre, 4, int), m - 4) * UIntArray::full(a@pre->s, 4, V) */;
void qcpo_vst1_u16(uint16_t *p, const uint16x4_t *a) /*@ With (m : Z) (V : list Z) Require 4 <= m && UShortArray::undef_full(p, m) * UShortArray::full(a->s, 4, V) Ensure UShortArray::full(p@pre, 4, n_vst1_u16(V)) * UShortArray::undef_full(pointer_offset(p@pre, 4, unsigned short), m - 4) * UShortArray::full(a@pre->s, 4, V) */;
void qcpo_vst1q_u16(uint16_t *p, const uint16x8_t *a) /*@ With (m : Z) (V : list Z) Require 8 <= m && UShortArray::undef_full(p, m) * UShortArray::full(a->s, 8, V) Ensure UShortArray::full(p@pre, 8, n_vst1q_u16(V)) * UShortArray::undef_full(pointer_offset(p@pre, 8, unsigned short), m - 8) * UShortArray::full(a@pre->s, 8, V) */;
void qcpo_vld1_lane_u32(uint32x2_t *qcp_r, const uint32_t *p, const uint32x2_t *src, int lane) /*@ With (base : Z) (n : Z) (idx : Z) (L : list Z) (X : list Z) Require 0 <= lane && lane <= 1 && 0 <= idx && idx + 1 <= n && p == pointer_offset(base, idx, unsigned int) && UIntArray::full(base, n, L) * UIntArray::full(src->s, 2, X) * UIntArray::undef_full(qcp_r->s, 2) Ensure UIntArray::full(base, n, L) * UIntArray::full(src@pre->s, 2, X) * UIntArray::full(qcp_r@pre->s, 2, n_vld1_lane_u32(win_get(idx, 1, L), X, lane@pre)) */;
void qcpo_vld2_lane_u32(uint32x2x2_t *qcp_r, const uint32_t *p, const uint32x2x2_t *src, int lane) /*@ With (base : Z) (n : Z) (idx : Z) (L : list Z) (X : list Z) Require 0 <= lane && lane <= 1 && 0 <= idx && idx + 2 <= n && p == pointer_offset(base, idx, unsigned int) && UIntArray::full(base, n, L) * UIntArray::full(src->s, 4, X) * UIntArray::undef_full(qcp_r->s, 4) Ensure UIntArray::full(base, n, L) * UIntArray::full(src@pre->s, 4, X) * UIntArray::full(qcp_r@pre->s, 4, n_vld2_lane_u32(win_get(idx, 2, L), X, lane@pre)) */;
void qcpo_tuple_get_uint32x2x2_t(uint32x2_t *qcp_r, const uint32x2x2_t *a0, int a1) /*@ With (X0 : list Z) Require 0 <= a1 && a1 <= 1 && UIntArray::full(a0->s, 4, X0) * UIntArray::undef_full(qcp_r->s, 2) Ensure UIntArray::full(a0@pre->s, 4, X0) * UIntArray::full(qcp_r@pre->s, 2, n_tuple_get_uint32x2x2_t(X0, a1@pre)) */;
void qcpo_tuple_set_uint32x2x2_t(uint32x2x2_t *dst, const uint32x2_t *src, int component) /*@ With (X : list Z) (V : list Z) Require 0 <= component && component <= 1 && UIntArray::full(dst->s, 4, X) * UIntArray::full(src->s, 2, V) Ensure UIntArray::full(dst@pre->s, 4, n_tuple_set_uint32x2x2_t(X, V, component@pre)) * UIntArray::full(src@pre->s, 2, V) */;
void qcpo_tuple_set_uint32x2x2_t(uint32x2x2_t *dst, const uint32x2_t *src, int component) /*@ partial With (S : list (option Z)) (V : list Z) Require 0 <= component && component <= 1 && UIntArray::mixed_full(dst->s, 4, S) * UIntArray::full(src->s, 2, V) Ensure UIntArray::mixed_full(dst@pre->s, 4, n_tuple_set_uint32x2x2_t_mixed(S, V, component@pre)) * UIntArray::full(src@pre->s, 2, V) */;
void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;
typedef unsigned long long uintptr_t;
/*@ Import Coq Require Import C17Packw.RvvProgress */
/*@ Extern Coq (PWMap :: *) (PWOutput :: *) (PWCall :: *) */
/*@ Extern Coq (c17_bias_window:PWMap->Z->Z->Prop) */
/*@ Extern Coq (pw_data: PWMap -> Assertion) (pw_output: list Z -> PWOutput -> Assertion)
 (pw_map_nodup:PWMap->Prop) (pw_window:PWMap->Z->Z->Prop)
 (NoDup:{A}->list A->Prop) (pw_write_window:list Z->Z->Z->Prop)
 (unsigned_last_nbits:Z->Z->Z)
 (c17_input_values:PWMap->Z->Z->list Z) (c17_input_rest:PWMap->Z->Z->Assertion)
 (c17_output_rest:list Z->PWOutput->Z->Z->Assertion)
 (c17_output_write:PWOutput->Z->Z->list Z->PWOutput)
 (c17_store_cap:list Z->Z->Z->Z->Z->Prop)
 (pw_get:PWMap->Z->Z) (pw_data_rest:PWMap->Z->Assertion)
 (pw_output_rest:list Z->PWOutput->Z->Assertion)
 (pw_output_put:PWOutput->Z->Z->PWOutput)
 (pw_program_storage: PWMap -> list Z -> PWCall -> Prop)
 (pw_program: PWMap -> PWCall -> PWOutput -> PWOutput)
 (pw_groups:PWCall->Z) (pw_channels:PWCall->Z) (pw_depth:PWCall->Z)
 (pw_extra_bytes:PWCall->Z) (pw_weights:PWCall->Z) (pw_bias:PWCall->Z)
 (pw_output_base:PWCall->Z) (pw_tile_bytes:PWCall->Z)
 (pw_group_weight:PWCall->Z->Z) (pw_bias_at:PWCall->Z->Z->Z)
 (pw_tile_weight:PWCall->Z->Z->Z) (pw_tile_output:PWCall->Z->Z->Z)
 (pw_group_state:PWMap->PWCall->PWOutput->Z->PWOutput)
 (pw_tile_state:PWMap->PWCall->PWOutput->Z->Z->PWOutput)
 (c17_pair_progress:PWMap->PWCall->PWOutput->Z->Z->Z->PWOutput)
 (c17_odd_progress:PWMap->PWCall->PWOutput->Z->Z->Z->PWOutput)
 (c17_four_progress:PWMap->PWCall->PWOutput->Z->Z->Z->PWOutput) */
/*@ include strategies "packw.strategies" */

/*@ Import Coq Require Import C17Initial.InitialFacts */
/*@ Extern Coq (c17_initial_params:PWCall->Z->Z->Z->Z->Z->Z->Z->Z->Z->Z->Prop) */
void test_neon(
  size_t g,
  size_t nc,
  size_t kc,
  size_t nr,
  size_t kr,
  size_t sr,
  const uint32_t* weights,
  const uint32_t* bias,
  const void* scale,
  uint32_t* packed_weights,
  size_t extra_bytes,
  const void* params)
/*@ With (F:PWMap) (W:list Z) (G:PWCall) (O:PWOutput)
 Require g>0 && nc>0 && kc>0 && weights>0 && packed_weights>0 &&
 g==pw_groups(G) && nc==pw_channels(G) && kc==pw_depth(G) &&
 nr==2 && kr==1 && sr==1 && extra_bytes==pw_extra_bytes(G) &&
 weights==pw_weights(G) && bias==pw_bias(G) && packed_weights==pw_output_base(G) &&
 pw_program_storage(F,W,G) && pw_map_nodup(F) && pw_data(F) * pw_output(W,O)
 Ensure pw_data(F) * pw_output(W,pw_program(F,G,O)) */
{
  qcp_assert(g != 0);
  qcp_assert(nc != 0);
  qcp_assert(kc != 0);
  qcp_assert(nr == 2);
  qcp_assert(kr == 1);
  qcp_assert(sr == 1);
  qcp_assert(weights != ((void*)0));
  qcp_assert(packed_weights != ((void*)0));
  uint32x2x2_t v00;
  { uint32x2_t qcpv_t1;
  qcpo_vdup_n_u32(&qcpv_t1, 0); qcpo_tuple_set_uint32x2x2_t(&v00, &qcpv_t1, 0) /*@ where(partial) */; }
  { uint32x2_t qcpv_t2;
  qcpo_vdup_n_u32(&qcpv_t2, 0); qcpo_tuple_set_uint32x2x2_t(&v00, &qcpv_t2, 1) /*@ where(partial) */; }
  do {
    
    const uint32_t* w0 = weights;
    size_t n = nc;
/*@ Inv exists V00, c17_initial_params(G,g@pre,nc@pre,kc@pre,nr@pre,kr@pre,sr@pre,extra_bytes@pre,weights@pre,bias@pre,packed_weights@pre) && Zlength(V00)==4 && nc==pw_channels(G) && kc==pw_depth(G) && nc>0 && kc>0 &&
 nr==2 && kr==1 && sr==1 && extra_bytes==pw_extra_bytes(G) &&
 scale==scale@pre && params==params@pre && pw_program_storage(F,W,G) && pw_map_nodup(F) && NoDup(W) &&
 0<=g && g<=pw_groups(G) && weights==pw_group_weight(G,(pw_groups(G)-g)) && 0<g && 0<=n && n<=nc && (nc-n)%2==0 &&
   w0==pw_tile_weight(G,(pw_groups(G)-g),((nc-n)/2)) && packed_weights==pw_tile_output(G,(pw_groups(G)-g),((nc-n)/2)) &&
   bias==pw_bias_at(G,(pw_groups(G)-g),nc-n) && pw_window(F,w0,n*kc) &&
   c17_store_cap(W,packed_weights,n,1,2) && c17_store_cap(W,packed_weights+0,n,1,2) && c17_store_cap(W,packed_weights+2,n,1,2*kc) && c17_bias_window(F,bias,n) && UIntArray::full(v00.s,4,V00) * pw_data(F) * pw_output(W,pw_tile_state(F,G,O,(pw_groups(G)-g),((nc-n)/2))) */
    for (; n >= 2; n -= 2) {
      if (bias != ((void*)0)) {
        uint32x2_t vb0;
        qcpo_vld1_u32(&vb0, bias) /*@ where base=bias, n=n, idx=0, L=c17_input_values(F,bias,n) */; bias += 2;
        qcpo_vst1_u32(packed_weights, &vb0) /*@ where m=2 */; packed_weights += 2;
      } else {
        uint32x2_t vzero;
        qcpo_vmov_n_u32(&vzero, 0);
        qcpo_vst1_u32(packed_weights, &vzero) /*@ where m=2 */; packed_weights += 2;
      }
      const uint32_t* w1 = w0 + kc;
      
      size_t k = kc;
/*@ Inv exists V00, c17_initial_params(G,g@pre,nc@pre,kc@pre,nr@pre,kr@pre,sr@pre,extra_bytes@pre,weights@pre,bias@pre,packed_weights@pre) && Zlength(V00)==4 && nc==pw_channels(G) && kc==pw_depth(G) && nc>0 && kc>0 &&
 nr==2 && kr==1 && sr==1 && extra_bytes==pw_extra_bytes(G) &&
 scale==scale@pre && params==params@pre && pw_program_storage(F,W,G) && pw_map_nodup(F) && NoDup(W) &&
 0<=g && g<=pw_groups(G) && weights==pw_group_weight(G,(pw_groups(G)-g)) && 0<g && 0<=n && n<=nc && (nc-n)%2==0 && 0<=k && k<=kc &&
   w0==pw_tile_weight(G,(pw_groups(G)-g),((nc-n)/2))+4*(kc-k) &&
   packed_weights==pw_tile_output(G,(pw_groups(G)-g),((nc-n)/2))+8+8*(kc-k) && pw_window(F,w0,k) &&
   c17_store_cap(W,packed_weights,k,0,2*k) && c17_store_cap(W,packed_weights+0,k,1,2) && c17_store_cap(W,packed_weights+2,k,2,2) && 2<=n && w1==pw_tile_weight(G,(pw_groups(G)-g),((nc-n)/2))+4*kc+4*(kc-k) && pw_window(F,w1,k) && bias==pw_bias_at(G,(pw_groups(G)-g),nc-n+2) && UIntArray::full(v00.s,4,V00) * pw_data(F) * pw_output(W,c17_pair_progress(F,G,O,(pw_groups(G)-g),((nc-n)/2),(kc-k))) */
      for (; k >= 2; k -= 2) {
        {
          uint32x2x2_t qcpv_t10;
          qcpo_vld2_lane_u32(&qcpv_t10, w0, &v00, 0) /*@ where base=w0, n=k, idx=0, L=c17_input_values(F,w0,k) */;
          qcp_copy_uint32x2x2_t(&v00, &qcpv_t10);
        } w0 += 2;
        {
          uint32x2x2_t qcpv_t11;
          qcpo_vld2_lane_u32(&qcpv_t11, w1, &v00, 1) /*@ where base=w1, n=k, idx=0, L=c17_input_values(F,w1,k) */;
          qcp_copy_uint32x2x2_t(&v00, &qcpv_t11);
        } w1 += 2;
        uint32x2_t qcpv_t3; qcpo_tuple_get_uint32x2x2_t(&qcpv_t3, &v00, 0); qcpo_vst1_u32(packed_weights + 0, &qcpv_t3) /*@ where m=2 */;
        uint32x2_t qcpv_t4; qcpo_tuple_get_uint32x2x2_t(&qcpv_t4, &v00, 1); qcpo_vst1_u32(packed_weights + 2, &qcpv_t4) /*@ where m=2 */;
        packed_weights += 4;
      }
      
/*@ Inv exists V00, c17_initial_params(G,g@pre,nc@pre,kc@pre,nr@pre,kr@pre,sr@pre,extra_bytes@pre,weights@pre,bias@pre,packed_weights@pre) && Zlength(V00)==4 && nc==pw_channels(G) && kc==pw_depth(G) && nc>0 && kc>0 &&
 nr==2 && kr==1 && sr==1 && extra_bytes==pw_extra_bytes(G) &&
 scale==scale@pre && params==params@pre && pw_program_storage(F,W,G) && pw_map_nodup(F) && NoDup(W) &&
 0<=g && g<=pw_groups(G) && weights==pw_group_weight(G,(pw_groups(G)-g)) && 0<g && 0<=n && n<=nc && (nc-n)%2==0 && 0<=k && k<=kc &&
   w0==pw_tile_weight(G,(pw_groups(G)-g),((nc-n)/2))+4*(kc-k) &&
   packed_weights==pw_tile_output(G,(pw_groups(G)-g),((nc-n)/2))+8+8*(kc-k) && pw_window(F,w0,k) &&
   c17_store_cap(W,packed_weights,k,0,2*k) && c17_store_cap(W,packed_weights+0,k,1,2) && c17_store_cap(W,packed_weights+2,k,2,2) && 2<=n && w1==pw_tile_weight(G,(pw_groups(G)-g),((nc-n)/2))+4*kc+4*(kc-k) && pw_window(F,w1,k) && bias==pw_bias_at(G,(pw_groups(G)-g),nc-n+2) && UIntArray::full(v00.s,4,V00) * pw_data(F) * pw_output(W,c17_pair_progress(F,G,O,(pw_groups(G)-g),((nc-n)/2),(kc-k))) */
      for (; k != 0; --k) {
 /*@ Given V00 */
        { uint32x2_t qcpv_t5; qcpo_tuple_get_uint32x2x2_t(&qcpv_t5, &v00, 0) /*@ where X0=V00 */; uint32x2_t qcpv_t6;
        qcpo_vld1_lane_u32(&qcpv_t6, w0, &qcpv_t5, 0) /*@ where base=w0, n=k, idx=0, L=c17_input_values(F,w0,k) */; qcpo_tuple_set_uint32x2x2_t(&v00, &qcpv_t6, 0) /*@ where(partial) */; } w0 += 1;
        { uint32x2_t qcpv_t7; qcpo_tuple_get_uint32x2x2_t(&qcpv_t7, &v00, 0) /*@ where X0=n_tuple_set_uint32x2x2_t(V00,n_vld1_lane_u32(win_get(0,1,c17_input_values(F,w0-1,k)),n_tuple_get_uint32x2x2_t(V00,0),0),0) */; uint32x2_t qcpv_t8;
        qcpo_vld1_lane_u32(&qcpv_t8, w1, &qcpv_t7, 1) /*@ where base=w1, n=k, idx=0, L=c17_input_values(F,w1,k) */; qcpo_tuple_set_uint32x2x2_t(&v00, &qcpv_t8, 0) /*@ where(partial) */; } w1 += 1;
        uint32x2_t qcpv_t9; qcpo_tuple_get_uint32x2x2_t(&qcpv_t9, &v00, 0) /*@ where X0=n_tuple_set_uint32x2x2_t(n_tuple_set_uint32x2x2_t(V00,n_vld1_lane_u32(win_get(0,1,c17_input_values(F,w0-1,k)),n_tuple_get_uint32x2x2_t(V00,0),0),0),n_vld1_lane_u32(win_get(0,1,c17_input_values(F,w1-1,k)),n_tuple_get_uint32x2x2_t(n_tuple_set_uint32x2x2_t(V00,n_vld1_lane_u32(win_get(0,1,c17_input_values(F,w0-1,k)),n_tuple_get_uint32x2x2_t(V00,0),0),0),0),1),0) */; qcpo_vst1_u32(packed_weights + 0, &qcpv_t9) /*@ where m=2 */;
        packed_weights += 2;
      }
      packed_weights = (uint32_t*) ((uintptr_t) packed_weights + extra_bytes);
      w0 = w1;
    }
/*@ Assert exists V00, c17_initial_params(G,g@pre,nc@pre,kc@pre,nr@pre,kr@pre,sr@pre,extra_bytes@pre,weights@pre,bias@pre,packed_weights@pre) && Zlength(V00)==4 && nc==pw_channels(G) && kc==pw_depth(G) && nc>0 && kc>0 &&
 nr==2 && kr==1 && sr==1 && extra_bytes==pw_extra_bytes(G) &&
 scale==scale@pre && params==params@pre && pw_program_storage(F,W,G) && pw_map_nodup(F) && NoDup(W) &&
 0<=g && g<=pw_groups(G) && weights==pw_group_weight(G,(pw_groups(G)-g)) && 0<g && 0<=n && n<=nc && n<2 && (nc-n)%2==0 &&
   w0==pw_tile_weight(G,(pw_groups(G)-g),((nc-n)/2)) && packed_weights==pw_tile_output(G,(pw_groups(G)-g),((nc-n)/2)) &&
   bias==pw_bias_at(G,(pw_groups(G)-g),nc-n) && pw_window(F,w0,n*kc) &&
   c17_store_cap(W,packed_weights,n,1,2) && c17_store_cap(W,packed_weights+0,n,1,2) && c17_store_cap(W,packed_weights+2,n,1,2*kc) && c17_bias_window(F,bias,n) && UIntArray::full(v00.s,4,V00) * pw_data(F) * pw_output(W,pw_tile_state(F,G,O,(pw_groups(G)-g),((nc-n)/2))) */
if (n != 0) {
      
      if (bias != ((void*)0)) {
        *packed_weights = *bias; bias += 1;
      } else {
        uint32x2_t vzero;
        qcpo_vmov_n_u32(&vzero, 0);
        qcpo_vst1_u32(packed_weights + 0, &vzero) /*@ where m=2 */;
      }
      packed_weights += 2;
      size_t k = kc;
      do {
        *packed_weights = *w0; w0 += 1;
        packed_weights += 2;
        k -= 1; 
      } /*@ Inv exists V00, c17_initial_params(G,g@pre,nc@pre,kc@pre,nr@pre,kr@pre,sr@pre,extra_bytes@pre,weights@pre,bias@pre,packed_weights@pre) && Zlength(V00)==4 && nc==pw_channels(G) && kc==pw_depth(G) && nc>0 && kc>0 &&
 nr==2 && kr==1 && sr==1 && extra_bytes==pw_extra_bytes(G) &&
 scale==scale@pre && params==params@pre && pw_program_storage(F,W,G) && pw_map_nodup(F) && NoDup(W) &&
 0<=g && g<=pw_groups(G) && weights==pw_group_weight(G,(pw_groups(G)-g)) && 0<g && 0<=n && n<=nc && (nc-n)%2==0 && 0<=k && k<=kc &&
   w0==pw_tile_weight(G,(pw_groups(G)-g),((nc-n)/2))+4*(kc-k) &&
   packed_weights==pw_tile_output(G,(pw_groups(G)-g),((nc-n)/2))+8+8*(kc-k) && pw_window(F,w0,k) &&
   c17_store_cap(W,packed_weights,k,0,2*k) && c17_store_cap(W,packed_weights+0,k,1,2) && c17_store_cap(W,packed_weights+2,k,2,2) && n==1 && bias==pw_bias_at(G,(pw_groups(G)-g),nc-n+1) && UIntArray::full(v00.s,4,V00) * pw_data(F) * pw_output(W,c17_odd_progress(F,G,O,(pw_groups(G)-g),((nc-n)/2),(kc-k))) */
 while (k != 0);
      packed_weights = (uint32_t*) ((uintptr_t) packed_weights + extra_bytes);
    }
    weights += nc * kc;
    g -= 1; 
  } /*@ Inv exists V00, c17_initial_params(G,g@pre,nc@pre,kc@pre,nr@pre,kr@pre,sr@pre,extra_bytes@pre,weights@pre,bias@pre,packed_weights@pre) && Zlength(V00)==4 && nc==pw_channels(G) && kc==pw_depth(G) && nc>0 && kc>0 &&
 nr==2 && kr==1 && sr==1 && extra_bytes==pw_extra_bytes(G) &&
 scale==scale@pre && params==params@pre && pw_program_storage(F,W,G) && pw_map_nodup(F) && NoDup(W) &&
 0<=g && g<=pw_groups(G) && weights==pw_group_weight(G,(pw_groups(G)-g)) && bias==pw_bias_at(G,(pw_groups(G)-g),0) && packed_weights==pw_tile_output(G,(pw_groups(G)-g),0) && UIntArray::full(v00.s,4,V00) * pw_data(F) * pw_output(W,pw_group_state(F,G,O,(pw_groups(G)-g))) */
 while (g != 0);
}
