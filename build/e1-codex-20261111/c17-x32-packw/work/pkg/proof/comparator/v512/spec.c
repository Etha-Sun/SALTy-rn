
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Extern Coq (CharArray::full : Z -> Z -> list Z -> Assertion)
               (CharArray::undef_full: Z -> Z -> Assertion)
               (UCharArray::full : Z -> Z -> list Z -> Assertion)
               (UCharArray::undef_full: Z -> Z -> Assertion)
               (UShortArray::full : Z -> Z -> list Z -> Assertion)
               (UShortArray::undef_full: Z -> Z -> Assertion)
               (UIntArray::full : Z -> Z -> list Z -> Assertion)
               (UIntArray::undef_full: Z -> Z -> Assertion)
               (IntArray::full : Z -> Z -> list Z -> Assertion)
               (IntArray::undef_full: Z -> Z -> Assertion)
               (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
               (FloatArray::undef_full: Z -> Z -> Assertion)
               (Znth: {A} -> Z -> list A -> A -> A)
               (sublist: {A} -> Z -> Z -> list A -> list A)
               (bits32 : fp32 -> Z)
               (rv_stride_last : Z -> Z -> Z)
               (rv_stride_width : Z -> Z -> Z)
               (vsl_ok : Z -> (Z -> Z) -> Prop)
               (vsl_app : (Z -> Z) -> Z -> Z)
               (rv_strided_tuple : Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z)
               (rv_vadd_vv_u16_list : Z -> list Z -> list Z -> list Z)
               (rv_vadd_vv_u32_list : Z -> list Z -> list Z -> list Z)
               (rv_vadd_vx_i32_list : Z -> list Z -> Z -> list Z)
               (rv_vand_vx_i8_list : Z -> list Z -> Z -> list Z)
               (rv_vand_vx_u16_list : Z -> list Z -> Z -> list Z)
               (rv_vand_vx_u32_list : Z -> list Z -> Z -> list Z)
               (rv_vfabs_list : Z -> list Z -> list Z)
               (rv_vfadd_vf_list : Z -> list Z -> Z -> list Z)
               (rv_vfadd_vv_list : Z -> list Z -> list Z -> list Z)
               (rv_vfcvt_f_x_list : Z -> list Z -> list Z)
               (rv_vfcvt_x_f_list : Z -> list Z -> list Z)
               (rv_vfdiv_vv_list : Z -> list Z -> list Z -> list Z)
               (rv_vfmacc_vf_list : Z -> list Z -> list Z -> Z -> list Z)
               (rv_vfmacc_vv_list : Z -> list Z -> list Z -> list Z -> list Z)
               (rv_vfmadd_vf_list : Z -> list Z -> list Z -> Z -> list Z)
               (rv_vfmadd_vv_list : Z -> list Z -> list Z -> list Z -> list Z)
               (rv_vfmax_vf_list : Z -> list Z -> Z -> list Z)
               (rv_vfmax_vv_list : Z -> list Z -> list Z -> list Z)
               (rv_vfmax_vv_tu_list : Z -> list Z -> list Z -> list Z)
               (rv_vfmerge_vfm_list : Z -> list Z -> Z -> list Z -> list Z)
               (rv_vfmin_vf_list : Z -> list Z -> Z -> list Z)
               (rv_vfmin_vv_list : Z -> list Z -> list Z -> list Z)
               (rv_vfmsub_vf_list : Z -> list Z -> list Z -> Z -> list Z)
               (rv_vfmul_vf_list : Z -> list Z -> Z -> list Z)
               (rv_vfmul_vv_list : Z -> list Z -> list Z -> list Z)
               (rv_vfmv_v_f_list : Z -> Z -> list Z)
               (rv_vfncvt_x_f_16_list : Z -> list Z -> list Z)
               (rv_vfredmax_val : Z -> list Z -> Z -> Z)
               (rv_vfrsub_vf_list : Z -> list Z -> Z -> list Z)
               (rv_vfsgnj_mu_list : Z -> list Z -> list Z -> list Z -> list Z)
               (rv_vfslide1down_vf_list : Z -> list Z -> Z -> list Z)
               (rv_vfslide1up_vf_list : Z -> list Z -> Z -> list Z)
               (rv_vfsub_vf_list : Z -> list Z -> Z -> list Z)
               (rv_vfsub_vv_list : Z -> list Z -> list Z -> list Z)
               (rv_vget_list : Z -> Z -> list Z -> list Z)
               (rv_vid_list : Z -> list Z)
               (rv_vle_f32_list : Z -> list fp32 -> list Z)
               (rv_vle_s32_list : Z -> list Z -> list Z)
               (rv_vle_s8_list : Z -> list Z -> list Z)
               (rv_vle_u32_list : Z -> list Z -> list Z)
               (rv_vle_u8_list : Z -> list Z -> list Z)
               (rv_vlseg6_list : Z -> Z -> list fp32 -> list Z -> list Z)
               (rv_vluxei8_list : Z -> list Z -> list Z -> list Z)
               (rv_vmacc32_list : Z -> list Z -> list Z -> Z -> list Z)
               (rv_vmadd32_list : Z -> list Z -> list Z -> Z -> list Z)
               (rv_vmand_list : Z -> list Z -> list Z -> list Z)
               (rv_vmax_s16_list : Z -> list Z -> Z -> list Z)
               (rv_vmax_s8_list : Z -> list Z -> Z -> list Z)
               (rv_vmax_s8_tu_list : Z -> list Z -> list Z -> list Z)
               (rv_vmax_u32_list : Z -> list Z -> Z -> list Z)
               (rv_vmax_u8_list : Z -> list Z -> Z -> list Z)
               (rv_vmax_u8_tu_list : Z -> list Z -> list Z -> list Z)
               (rv_vmerge_vvm_list : Z -> list Z -> list Z -> list Z -> list Z)
               (rv_vmerge_vxm16_list : Z -> list Z -> Z -> list Z -> list Z)
               (rv_vmerge_vxm_list : Z -> list Z -> Z -> list Z -> list Z)
               (rv_vmfeq_vv_list : Z -> list Z -> list Z -> list Z)
               (rv_vmfgt_vv_list : Z -> list Z -> list Z -> list Z)
               (rv_vmflt_vf_list : Z -> list Z -> Z -> list Z)
               (rv_vmfne_vv_list : Z -> list Z -> list Z -> list Z)
               (rv_vmin_s8_list : Z -> list Z -> Z -> list Z)
               (rv_vmin_s8_tu_list : Z -> list Z -> list Z -> list Z)
               (rv_vmin_u8_list : Z -> list Z -> Z -> list Z)
               (rv_vmin_u8_tu_list : Z -> list Z -> list Z -> list Z)
               (rv_vmsge_vx_list : Z -> list Z -> Z -> list Z)
               (rv_vmsgt_s8_list : Z -> list Z -> Z -> list Z)
               (rv_vmsle_s32_list : Z -> list Z -> Z -> list Z)
               (rv_vmslt_vx_list : Z -> list Z -> Z -> list Z)
               (rv_vmul_vv_i32_list : Z -> list Z -> list Z -> list Z)
               (rv_vmul_vx_i32_list : Z -> list Z -> Z -> list Z)
               (rv_vmv_v_x_u16_list : Z -> Z -> list Z)
               (rv_vmv_v_x_u32_list : Z -> Z -> list Z)
               (rv_vmv_x_s_s8 : list Z -> Z)
               (rv_vmv_x_s_u8 : list Z -> Z)
               (rv_vnclip_16_8_general_list : Z -> list Z -> Z -> Z -> list Z)
               (rv_vnclip_16_8_list : Z -> list Z -> list Z)
               (rv_vnclip_32_16_general_list : Z -> list Z -> Z -> Z -> list Z)
               (rv_vnclip_32_16_list : Z -> list Z -> list Z)
               (rv_vnclipu_16_8_general_list : Z -> list Z -> Z -> Z -> list Z)
               (rv_vncvt_16_8_list : Z -> list Z -> list Z)
               (rv_vncvt_32_16_list : Z -> list Z -> list Z)
               (rv_vnsra_32_16_list : Z -> list Z -> Z -> list Z)
               (rv_vnsrl_32_16_list : Z -> list Z -> Z -> list Z)
               (rv_vor_vv_u16_list : Z -> list Z -> list Z -> list Z)
               (rv_vor_vx_u32_list : Z -> list Z -> Z -> list Z)
               (rv_vredmax_s8_val : Z -> list Z -> Z -> Z)
               (rv_vredmax_u8_val : Z -> list Z -> Z -> Z)
               (rv_vredmin_s8_val : Z -> list Z -> Z -> Z)
               (rv_vredmin_u8_val : Z -> list Z -> Z -> Z)
               (rv_vreinterpret : list Z -> list Z)
               (rv_vrgather_vv_list : Z -> Z -> list Z -> list Z -> list Z)
               (rv_vrsub16_list : Z -> list Z -> Z -> list Z)
               (rv_vsadd16_list : Z -> list Z -> Z -> list Z)
               (rv_vsadd8_list : Z -> list Z -> Z -> list Z)
               (rv_vse_f32_list : Z -> list Z -> list fp32)
               (rv_vse_s32_list : Z -> list Z -> list Z)
               (rv_vse_s8_list : Z -> list Z -> list Z)
               (rv_vse_u16_list : Z -> list Z -> list Z)
               (rv_vse_u32_list : Z -> list Z -> list Z)
               (rv_vse_u8_list : Z -> list Z -> list Z)
               (rv_vset_list : Z -> Z -> list Z -> list Z -> list Z)
               (rv_vsext_vf4_list : Z -> list Z -> list Z)
               (rv_vsll16_list : Z -> list Z -> Z -> list Z)
               (rv_vsll_vx_i8_list : Z -> list Z -> Z -> list Z)
               (rv_vsll_vx_u32_list : Z -> list Z -> Z -> list Z)
               (rv_vsmul16_vv_list : Z -> list Z -> list Z -> Z -> list Z)
               (rv_vsmul16_vx_list : Z -> list Z -> Z -> Z -> list Z)
               (rv_vsra_vx_i32_list : Z -> list Z -> Z -> list Z)
               (rv_vsseg_list : Z -> Z -> Z -> list Z -> list Z)
               (rv_vsub_vx_i32_list : Z -> list Z -> Z -> list Z)
               (rv_vundefined : list Z -> list Z)
               (rv_vwadd_wv_i16_list : Z -> list Z -> list Z -> list Z)
               (rv_vwadd_wv_i32_list : Z -> list Z -> list Z -> list Z)
               (rv_vwaddu32_16_list : Z -> list Z -> list Z -> list Z)
               (rv_vwaddu8_16_list : Z -> list Z -> list Z -> list Z)
               (rv_vwmul16_32_list : Z -> list Z -> list Z -> list Z)
               (rv_vwmul_vx_i8_list : Z -> list Z -> Z -> list Z)
               (rv_vwsub8_16_list : Z -> list Z -> Z -> list Z)
               (rv_vzext16_list : Z -> list Z -> list Z)
               (rv_vzext8_list : Z -> list Z -> list Z) */
typedef unsigned long long size_t;
typedef signed char int8_t;
typedef unsigned char uint8_t;
typedef int int32_t;
typedef unsigned int uint32_t;
typedef unsigned short uint16_t;
typedef struct vbool16_t { unsigned char s[32]; } vbool16_t;
typedef struct vbool2_t { unsigned char s[256]; } vbool2_t;
typedef struct vbool32_t { unsigned char s[16]; } vbool32_t;
typedef struct vbool4_t { unsigned char s[128]; } vbool4_t;
typedef struct vbool8_t { unsigned char s[64]; } vbool8_t;
typedef struct vfloat32m1_t { unsigned int s[16]; } vfloat32m1_t;
typedef struct vfloat32m1x6_t { unsigned int s[96]; } vfloat32m1x6_t;
typedef struct vfloat32m2_t { unsigned int s[32]; } vfloat32m2_t;
typedef struct vfloat32m4_t { unsigned int s[64]; } vfloat32m4_t;
typedef struct vfloat32m8_t { unsigned int s[128]; } vfloat32m8_t;
typedef struct vint16m1_t { unsigned short s[32]; } vint16m1_t;
typedef struct vint16m2_t { unsigned short s[64]; } vint16m2_t;
typedef struct vint16m4_t { unsigned short s[128]; } vint16m4_t;
typedef struct vint16m8_t { unsigned short s[256]; } vint16m8_t;
typedef struct vint32m1_t { unsigned int s[16]; } vint32m1_t;
typedef struct vint32m2_t { unsigned int s[32]; } vint32m2_t;
typedef struct vint32m4_t { unsigned int s[64]; } vint32m4_t;
typedef struct vint32m8_t { unsigned int s[128]; } vint32m8_t;
typedef struct vint8m1_t { unsigned char s[64]; } vint8m1_t;
typedef struct vint8m2_t { unsigned char s[128]; } vint8m2_t;
typedef struct vint8m4_t { unsigned char s[256]; } vint8m4_t;
typedef struct vint8m8_t { unsigned char s[512]; } vint8m8_t;
typedef struct vint8mf2_t { unsigned char s[32]; } vint8mf2_t;
typedef struct vuint16m4_t { unsigned short s[128]; } vuint16m4_t;
typedef struct vuint32m1_t { unsigned int s[16]; } vuint32m1_t;
typedef struct vuint32m2_t { unsigned int s[32]; } vuint32m2_t;
typedef struct vuint32m2x2_t { unsigned int s[64]; } vuint32m2x2_t;
typedef struct vuint32m2x3_t { unsigned int s[96]; } vuint32m2x3_t;
typedef struct vuint32m2x4_t { unsigned int s[128]; } vuint32m2x4_t;
typedef struct vuint32m8_t { unsigned int s[128]; } vuint32m8_t;
typedef struct vuint8m1_t { unsigned char s[64]; } vuint8m1_t;
typedef struct vuint8m2_t { unsigned char s[128]; } vuint8m2_t;
typedef struct vuint8m8_t { unsigned char s[512]; } vuint8m8_t;
size_t __riscv_vsetvl_e32m1(size_t avl)
/*@ With (vf : Z -> Z)
    Require 0 < avl && vsl_ok(16, vf) && emp
    Ensure __return == vsl_app(vf, avl@pre) && vsl_ok(16, vf) &&
           1 <= __return && __return <= avl@pre && __return <= 16 && emp */;
size_t __riscv_vsetvl_e32m2(size_t avl)
/*@ With (vf : Z -> Z)
    Require 0 < avl && vsl_ok(32, vf) && emp
    Ensure __return == vsl_app(vf, avl@pre) && vsl_ok(32, vf) &&
           1 <= __return && __return <= avl@pre && __return <= 32 && emp */;
size_t __riscv_vsetvl_e32m4(size_t avl)
/*@ With (vf : Z -> Z)
    Require 0 < avl && vsl_ok(64, vf) && emp
    Ensure __return == vsl_app(vf, avl@pre) && vsl_ok(64, vf) &&
           1 <= __return && __return <= avl@pre && __return <= 64 && emp */;
size_t __riscv_vsetvl_e32m8(size_t avl)
/*@ With (vf : Z -> Z)
    Require 0 < avl && vsl_ok(128, vf) && emp
    Ensure __return == vsl_app(vf, avl@pre) && vsl_ok(128, vf) &&
           1 <= __return && __return <= avl@pre && __return <= 128 && emp */;
size_t __riscv_vsetvl_e8m1(size_t avl)
/*@ With (vf : Z -> Z)
    Require 0 < avl && vsl_ok(64, vf) && emp
    Ensure __return == vsl_app(vf, avl@pre) && vsl_ok(64, vf) &&
           1 <= __return && __return <= avl@pre && __return <= 64 && emp */;
size_t __riscv_vsetvl_e8m2(size_t avl)
/*@ With (vf : Z -> Z)
    Require 0 < avl && vsl_ok(128, vf) && emp
    Ensure __return == vsl_app(vf, avl@pre) && vsl_ok(128, vf) &&
           1 <= __return && __return <= avl@pre && __return <= 128 && emp */;
size_t __riscv_vsetvl_e8m4(size_t avl)
/*@ With (vf : Z -> Z)
    Require 0 < avl && vsl_ok(256, vf) && emp
    Ensure __return == vsl_app(vf, avl@pre) && vsl_ok(256, vf) &&
           1 <= __return && __return <= avl@pre && __return <= 256 && emp */;
size_t __riscv_vsetvl_e8m8(size_t avl)
/*@ With (vf : Z -> Z)
    Require 0 < avl && vsl_ok(512, vf) && emp
    Ensure __return == vsl_app(vf, avl@pre) && vsl_ok(512, vf) &&
           1 <= __return && __return <= avl@pre && __return <= 512 && emp */;
size_t __riscv_vsetvlmax_e16m8()
/*@ Require emp
    Ensure __return == 256 && emp */;
size_t __riscv_vsetvlmax_e32m1()
/*@ Require emp
    Ensure __return == 16 && emp */;
size_t __riscv_vsetvlmax_e32m2()
/*@ Require emp
    Ensure __return == 32 && emp */;
size_t __riscv_vsetvlmax_e32m4()
/*@ Require emp
    Ensure __return == 64 && emp */;
size_t __riscv_vsetvlmax_e32m8()
/*@ Require emp
    Ensure __return == 128 && emp */;
size_t __riscv_vsetvlmax_e8m2()
/*@ Require emp
    Ensure __return == 128 && emp */;
void qcp_p_copy_vfloat32m1_t(vfloat32m1_t *qcp_r, const vfloat32m1_t *qcp_a)
/*@ With (V : list Z)
    Require UIntArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a->s, 16, V)
    Ensure UIntArray::full(qcp_a@pre->s, 16, V) * UIntArray::full(qcp_r@pre->s, 16, V) */;
void qcp_p_copy_vfloat32m2_t(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a)
/*@ With (V : list Z)
    Require UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a->s, 32, V)
    Ensure UIntArray::full(qcp_a@pre->s, 32, V) * UIntArray::full(qcp_r@pre->s, 32, V) */;
void qcp_p_copy_vfloat32m4_t(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a)
/*@ With (V : list Z)
    Require UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a->s, 64, V)
    Ensure UIntArray::full(qcp_a@pre->s, 64, V) * UIntArray::full(qcp_r@pre->s, 64, V) */;
void qcp_p_copy_vfloat32m8_t(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a)
/*@ With (V : list Z)
    Require UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a->s, 128, V)
    Ensure UIntArray::full(qcp_a@pre->s, 128, V) * UIntArray::full(qcp_r@pre->s, 128, V) */;
void qcp_p_copy_vint16m2_t(vint16m2_t *qcp_r, const vint16m2_t *qcp_a)
/*@ With (V : list Z)
    Require UShortArray::undef_full(qcp_r->s, 64) * UShortArray::full(qcp_a->s, 64, V)
    Ensure UShortArray::full(qcp_a@pre->s, 64, V) * UShortArray::full(qcp_r@pre->s, 64, V) */;
void qcp_p_copy_vint16m4_t(vint16m4_t *qcp_r, const vint16m4_t *qcp_a)
/*@ With (V : list Z)
    Require UShortArray::undef_full(qcp_r->s, 128) * UShortArray::full(qcp_a->s, 128, V)
    Ensure UShortArray::full(qcp_a@pre->s, 128, V) * UShortArray::full(qcp_r@pre->s, 128, V) */;
void qcp_p_copy_vint16m8_t(vint16m8_t *qcp_r, const vint16m8_t *qcp_a)
/*@ With (V : list Z)
    Require UShortArray::undef_full(qcp_r->s, 256) * UShortArray::full(qcp_a->s, 256, V)
    Ensure UShortArray::full(qcp_a@pre->s, 256, V) * UShortArray::full(qcp_r@pre->s, 256, V) */;
void qcp_p_copy_vint32m1_t(vint32m1_t *qcp_r, const vint32m1_t *qcp_a)
/*@ With (V : list Z)
    Require UIntArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a->s, 16, V)
    Ensure UIntArray::full(qcp_a@pre->s, 16, V) * UIntArray::full(qcp_r@pre->s, 16, V) */;
void qcp_p_copy_vint32m2_t(vint32m2_t *qcp_r, const vint32m2_t *qcp_a)
/*@ With (V : list Z)
    Require UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a->s, 32, V)
    Ensure UIntArray::full(qcp_a@pre->s, 32, V) * UIntArray::full(qcp_r@pre->s, 32, V) */;
void qcp_p_copy_vint32m4_t(vint32m4_t *qcp_r, const vint32m4_t *qcp_a)
/*@ With (V : list Z)
    Require UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a->s, 64, V)
    Ensure UIntArray::full(qcp_a@pre->s, 64, V) * UIntArray::full(qcp_r@pre->s, 64, V) */;
void qcp_p_copy_vint32m8_t(vint32m8_t *qcp_r, const vint32m8_t *qcp_a)
/*@ With (V : list Z)
    Require UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a->s, 128, V)
    Ensure UIntArray::full(qcp_a@pre->s, 128, V) * UIntArray::full(qcp_r@pre->s, 128, V) */;
void qcp_p_copy_vint8m1_t(vint8m1_t *qcp_r, const vint8m1_t *qcp_a)
/*@ With (V : list Z)
    Require UCharArray::undef_full(qcp_r->s, 64) * UCharArray::full(qcp_a->s, 64, V)
    Ensure UCharArray::full(qcp_a@pre->s, 64, V) * UCharArray::full(qcp_r@pre->s, 64, V) */;
void qcp_p_copy_vint8m2_t(vint8m2_t *qcp_r, const vint8m2_t *qcp_a)
/*@ With (V : list Z)
    Require UCharArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a->s, 128, V)
    Ensure UCharArray::full(qcp_a@pre->s, 128, V) * UCharArray::full(qcp_r@pre->s, 128, V) */;
void qcp_p_copy_vint8m4_t(vint8m4_t *qcp_r, const vint8m4_t *qcp_a)
/*@ With (V : list Z)
    Require UCharArray::undef_full(qcp_r->s, 256) * UCharArray::full(qcp_a->s, 256, V)
    Ensure UCharArray::full(qcp_a@pre->s, 256, V) * UCharArray::full(qcp_r@pre->s, 256, V) */;
void qcp_p_copy_vint8m8_t(vint8m8_t *qcp_r, const vint8m8_t *qcp_a)
/*@ With (V : list Z)
    Require UCharArray::undef_full(qcp_r->s, 512) * UCharArray::full(qcp_a->s, 512, V)
    Ensure UCharArray::full(qcp_a@pre->s, 512, V) * UCharArray::full(qcp_r@pre->s, 512, V) */;
void qcp_p_copy_vuint16m4_t(vuint16m4_t *qcp_r, const vuint16m4_t *qcp_a)
/*@ With (V : list Z)
    Require UShortArray::undef_full(qcp_r->s, 128) * UShortArray::full(qcp_a->s, 128, V)
    Ensure UShortArray::full(qcp_a@pre->s, 128, V) * UShortArray::full(qcp_r@pre->s, 128, V) */;
void qcp_p_copy_vuint32m2x2_t(vuint32m2x2_t *qcp_r, const vuint32m2x2_t *qcp_a)
/*@ With (V : list Z)
    Require UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a->s, 64, V)
    Ensure UIntArray::full(qcp_a@pre->s, 64, V) * UIntArray::full(qcp_r@pre->s, 64, V) */;
void qcp_p_copy_vuint32m8_t(vuint32m8_t *qcp_r, const vuint32m8_t *qcp_a)
/*@ With (V : list Z)
    Require UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a->s, 128, V)
    Ensure UIntArray::full(qcp_a@pre->s, 128, V) * UIntArray::full(qcp_r@pre->s, 128, V) */;
void qcp_p_copy_vuint8m2_t(vuint8m2_t *qcp_r, const vuint8m2_t *qcp_a)
/*@ With (V : list Z)
    Require UCharArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a->s, 128, V)
    Ensure UCharArray::full(qcp_a@pre->s, 128, V) * UCharArray::full(qcp_r@pre->s, 128, V) */;
void qcp_p_copy_vuint8m8_t(vuint8m8_t *qcp_r, const vuint8m8_t *qcp_a)
/*@ With (V : list Z)
    Require UCharArray::undef_full(qcp_r->s, 512) * UCharArray::full(qcp_a->s, 512, V)
    Ensure UCharArray::full(qcp_a@pre->s, 512, V) * UCharArray::full(qcp_r@pre->s, 512, V) */;
void qcp_p_vadd_vv_i32m8(vint32m8_t *qcp_r, const vint32m8_t *qcp_a0, const vint32m8_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A) * UIntArray::full(qcp_a1->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_a1@pre->s, 128, B) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vadd_vv_u32_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vadd_vv_u16m4(vuint16m4_t *qcp_r, const vuint16m4_t *qcp_a0, const vuint16m4_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UShortArray::undef_full(qcp_r->s, 128) * UShortArray::full(qcp_a0->s, 128, A) * UShortArray::full(qcp_a1->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UShortArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_a1@pre->s, 128, B) * UShortArray::full(qcp_r@pre->s, 128, app(rv_vadd_vv_u16_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vadd_vv_u32m2(vuint32m2_t *qcp_r, const vuint32m2_t *qcp_a0, const vuint32m2_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A) * UIntArray::full(qcp_a1->s, 32, B)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_a1@pre->s, 32, B) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vadd_vv_u32_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vadd_vv_u32m8(vuint32m8_t *qcp_r, const vuint32m8_t *qcp_a0, const vuint32m8_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A) * UIntArray::full(qcp_a1->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_a1@pre->s, 128, B) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vadd_vv_u32_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vadd_vx_i32m1(vint32m1_t *qcp_r, const vint32m1_t *qcp_a0, int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 16 && UIntArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a0->s, 16, A)
    Ensure exists T, Zlength(T) == 16 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 16, A) * UIntArray::full(qcp_r@pre->s, 16, app(rv_vadd_vx_i32_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vadd_vx_i32m2(vint32m2_t *qcp_r, const vint32m2_t *qcp_a0, int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vadd_vx_i32_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vadd_vx_u32m8(vuint32m8_t *qcp_r, const vuint32m8_t *qcp_a0, unsigned int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vadd_vx_i32_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vand_vx_i32m8(vint32m8_t *qcp_r, const vint32m8_t *qcp_a0, int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vand_vx_u32_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vand_vx_i8m1(vint8m1_t *qcp_r, const vint8m1_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UCharArray::undef_full(qcp_r->s, 64) * UCharArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UCharArray::full(qcp_a0@pre->s, 64, A) * UCharArray::full(qcp_r@pre->s, 64, app(rv_vand_vx_i8_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vand_vx_u16m4(vuint16m4_t *qcp_r, const vuint16m4_t *qcp_a0, unsigned short qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UShortArray::undef_full(qcp_r->s, 128) * UShortArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UShortArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_r@pre->s, 128, app(rv_vand_vx_u16_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vand_vx_u32m2(vuint32m2_t *qcp_r, const vuint32m2_t *qcp_a0, unsigned int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vand_vx_u32_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vand_vx_u32m8(vuint32m8_t *qcp_r, const vuint32m8_t *qcp_a0, unsigned int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vand_vx_u32_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vfabs_v_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, size_t qcp_a1)
/*@ With (A : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vfabs_list(qcp_a1@pre, A), T)) */;
void qcp_p_vfadd_vf_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfadd_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfadd_vf_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfadd_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfadd_vv_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, const vfloat32m2_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A) * UIntArray::full(qcp_a1->s, 32, B)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_a1@pre->s, 32, B) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfadd_vv_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vfadd_vv_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A) * UIntArray::full(qcp_a1->s, 64, B)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_a1@pre->s, 64, B) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfadd_vv_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vfcvt_f_x_v_f32m4(vfloat32m4_t *qcp_r, const vint32m4_t *qcp_a0, size_t qcp_a1)
/*@ With (A : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a1@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfcvt_f_x_list(qcp_a1@pre, A), T)) */;
void qcp_p_vfcvt_f_x_v_f32m8(vfloat32m8_t *qcp_r, const vint32m8_t *qcp_a0, size_t qcp_a1)
/*@ With (A : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vfcvt_f_x_list(qcp_a1@pre, A), T)) */;
void qcp_p_vfcvt_x_f_v_i32m2(vint32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, size_t qcp_a1)
/*@ With (A : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a1@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfcvt_x_f_list(qcp_a1@pre, A), T)) */;
void qcp_p_vfcvt_x_f_v_i32m8(vint32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, size_t qcp_a1)
/*@ With (A : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vfcvt_x_f_list(qcp_a1@pre, A), T)) */;
void qcp_p_vfdiv_vv_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, const vfloat32m2_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A) * UIntArray::full(qcp_a1->s, 32, B)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_a1@pre->s, 32, B) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfdiv_vv_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vfmacc_vf_f32m1(vfloat32m1_t *qcp_r, const vfloat32m1_t *qcp_a0, float qcp_a1, const vfloat32m1_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 16 && UIntArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a0->s, 16, A) * UIntArray::full(qcp_a2->s, 16, B)
    Ensure exists T, Zlength(T) == 16 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 16, A) * UIntArray::full(qcp_a2@pre->s, 16, B) * UIntArray::full(qcp_r@pre->s, 16, app(rv_vfmacc_vf_list(qcp_a3@pre, A, B, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmacc_vf_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, float qcp_a1, const vfloat32m2_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A) * UIntArray::full(qcp_a2->s, 32, B)
    Ensure exists T, Zlength(T) == 32 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_a2@pre->s, 32, B) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfmacc_vf_list(qcp_a3@pre, A, B, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmacc_vf_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, float qcp_a1, const vfloat32m4_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A) * UIntArray::full(qcp_a2->s, 64, B)
    Ensure exists T, Zlength(T) == 64 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_a2@pre->s, 64, B) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfmacc_vf_list(qcp_a3@pre, A, B, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmacc_vv_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, const vfloat32m2_t *qcp_a1, const vfloat32m2_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z) (C : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A) * UIntArray::full(qcp_a1->s, 32, B) * UIntArray::full(qcp_a2->s, 32, C)
    Ensure exists T, Zlength(T) == 32 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_a1@pre->s, 32, B) * UIntArray::full(qcp_a2@pre->s, 32, C) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfmacc_vv_list(qcp_a3@pre, A, B, C), T)) */;
void qcp_p_vfmacc_vv_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, const vfloat32m4_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z) (C : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A) * UIntArray::full(qcp_a1->s, 64, B) * UIntArray::full(qcp_a2->s, 64, C)
    Ensure exists T, Zlength(T) == 64 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_a1@pre->s, 64, B) * UIntArray::full(qcp_a2@pre->s, 64, C) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfmacc_vv_list(qcp_a3@pre, A, B, C), T)) */;
void qcp_p_vfmadd_vf_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, float qcp_a1, const vfloat32m2_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A) * UIntArray::full(qcp_a2->s, 32, B)
    Ensure exists T, Zlength(T) == 32 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_a2@pre->s, 32, B) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfmadd_vf_list(qcp_a3@pre, A, B, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmadd_vf_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, float qcp_a1, const vfloat32m4_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A) * UIntArray::full(qcp_a2->s, 64, B)
    Ensure exists T, Zlength(T) == 64 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_a2@pre->s, 64, B) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfmadd_vf_list(qcp_a3@pre, A, B, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmadd_vf_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, float qcp_a1, const vfloat32m8_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A) * UIntArray::full(qcp_a2->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_a2@pre->s, 128, B) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vfmadd_vf_list(qcp_a3@pre, A, B, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmadd_vv_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, const vfloat32m2_t *qcp_a1, const vfloat32m2_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z) (C : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A) * UIntArray::full(qcp_a1->s, 32, B) * UIntArray::full(qcp_a2->s, 32, C)
    Ensure exists T, Zlength(T) == 32 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_a1@pre->s, 32, B) * UIntArray::full(qcp_a2@pre->s, 32, C) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfmadd_vv_list(qcp_a3@pre, A, B, C), T)) */;
void qcp_p_vfmax_vf_f32m1(vfloat32m1_t *qcp_r, const vfloat32m1_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 16 && UIntArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a0->s, 16, A)
    Ensure exists T, Zlength(T) == 16 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 16, A) * UIntArray::full(qcp_r@pre->s, 16, app(rv_vfmax_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmax_vf_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfmax_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmax_vf_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfmax_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmax_vf_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vfmax_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmax_vv_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A) * UIntArray::full(qcp_a1->s, 64, B)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_a1@pre->s, 64, B) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfmax_vv_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vfmax_vv_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, const vfloat32m8_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A) * UIntArray::full(qcp_a1->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_a1@pre->s, 128, B) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vfmax_vv_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vfmax_vv_f32m8_tu(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, const vfloat32m8_t *qcp_a1, const vfloat32m8_t *qcp_a2, size_t qcp_a3)
/*@ With (M : list Z) (Y : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a3 && qcp_a3 <= 128 &&
            UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a1->s, 128, M) * UIntArray::full(qcp_a2->s, 128, Y)
    Ensure UIntArray::full(qcp_a1@pre->s, 128, M) * UIntArray::full(qcp_a2@pre->s, 128, Y) *
           UIntArray::full(qcp_r@pre->s, 128, rv_vfmax_vv_tu_list(qcp_a3@pre, M, Y)) */;
void qcp_p_vfmerge_vfm_f32m1(vfloat32m1_t *qcp_r, const vfloat32m1_t *qcp_a0, float qcp_a1, const vbool32_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 16 && UIntArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a0->s, 16, A) * UCharArray::full(qcp_a2->s, 16, B)
    Ensure exists T, Zlength(T) == 16 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 16, A) * UCharArray::full(qcp_a2@pre->s, 16, B) * UIntArray::full(qcp_r@pre->s, 16, app(rv_vfmerge_vfm_list(qcp_a3@pre, A, bits32(qcp_a1@pre), B), T)) */;
void qcp_p_vfmerge_vfm_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, float qcp_a1, const vbool16_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A) * UCharArray::full(qcp_a2->s, 32, B)
    Ensure exists T, Zlength(T) == 32 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UCharArray::full(qcp_a2@pre->s, 32, B) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfmerge_vfm_list(qcp_a3@pre, A, bits32(qcp_a1@pre), B), T)) */;
void qcp_p_vfmerge_vfm_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, float qcp_a1, const vbool8_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A) * UCharArray::full(qcp_a2->s, 64, B)
    Ensure exists T, Zlength(T) == 64 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UCharArray::full(qcp_a2@pre->s, 64, B) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfmerge_vfm_list(qcp_a3@pre, A, bits32(qcp_a1@pre), B), T)) */;
void qcp_p_vfmerge_vfm_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, float qcp_a1, const vbool4_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A) * UCharArray::full(qcp_a2->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UCharArray::full(qcp_a2@pre->s, 128, B) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vfmerge_vfm_list(qcp_a3@pre, A, bits32(qcp_a1@pre), B), T)) */;
void qcp_p_vfmin_vf_f32m1(vfloat32m1_t *qcp_r, const vfloat32m1_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 16 && UIntArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a0->s, 16, A)
    Ensure exists T, Zlength(T) == 16 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 16, A) * UIntArray::full(qcp_r@pre->s, 16, app(rv_vfmin_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmin_vf_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfmin_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmin_vf_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfmin_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmin_vf_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vfmin_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmin_vv_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A) * UIntArray::full(qcp_a1->s, 64, B)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_a1@pre->s, 64, B) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfmin_vv_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vfmsub_vf_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, float qcp_a1, const vfloat32m2_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A) * UIntArray::full(qcp_a2->s, 32, B)
    Ensure exists T, Zlength(T) == 32 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_a2@pre->s, 32, B) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfmsub_vf_list(qcp_a3@pre, A, B, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmul_vf_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfmul_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmul_vf_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfmul_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmul_vf_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vfmul_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfmul_vv_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, const vfloat32m2_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A) * UIntArray::full(qcp_a1->s, 32, B)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_a1@pre->s, 32, B) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfmul_vv_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vfmul_vv_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A) * UIntArray::full(qcp_a1->s, 64, B)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_a1@pre->s, 64, B) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfmul_vv_list(qcp_a2@pre, A, B), T)) */;
float qcp_p_vfmv_f_s_f32m1_f32(const vfloat32m1_t *qcp_a0)
/*@ With (B : list Z)
    Require UIntArray::full(qcp_a0->s, 16, B)
    Ensure bits32(__return) == Znth(0, B, 0) && UIntArray::full(qcp_a0@pre->s, 16, B) */;
void qcp_p_vfmv_v_f_f32m1(vfloat32m1_t *qcp_r, float qcp_a0, size_t qcp_a1)
/*@ Require 0 <= qcp_a1 && qcp_a1 <= 16 && UIntArray::undef_full(qcp_r->s, 16)
    Ensure exists T, Zlength(T) == 16 - qcp_a1@pre &&
           UIntArray::full(qcp_r@pre->s, 16, app(rv_vfmv_v_f_list(qcp_a1@pre, bits32(qcp_a0@pre)), T)) */;
void qcp_p_vfmv_v_f_f32m2(vfloat32m2_t *qcp_r, float qcp_a0, size_t qcp_a1)
/*@ Require 0 <= qcp_a1 && qcp_a1 <= 32 && UIntArray::undef_full(qcp_r->s, 32)
    Ensure exists T, Zlength(T) == 32 - qcp_a1@pre &&
           UIntArray::full(qcp_r@pre->s, 32, app(rv_vfmv_v_f_list(qcp_a1@pre, bits32(qcp_a0@pre)), T)) */;
void qcp_p_vfmv_v_f_f32m4(vfloat32m4_t *qcp_r, float qcp_a0, size_t qcp_a1)
/*@ Require 0 <= qcp_a1 && qcp_a1 <= 64 && UIntArray::undef_full(qcp_r->s, 64)
    Ensure exists T, Zlength(T) == 64 - qcp_a1@pre &&
           UIntArray::full(qcp_r@pre->s, 64, app(rv_vfmv_v_f_list(qcp_a1@pre, bits32(qcp_a0@pre)), T)) */;
void qcp_p_vfmv_v_f_f32m8(vfloat32m8_t *qcp_r, float qcp_a0, size_t qcp_a1)
/*@ Require 0 <= qcp_a1 && qcp_a1 <= 128 && UIntArray::undef_full(qcp_r->s, 128)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UIntArray::full(qcp_r@pre->s, 128, app(rv_vfmv_v_f_list(qcp_a1@pre, bits32(qcp_a0@pre)), T)) */;
void qcp_p_vfncvt_x_f_w_i16m4(vint16m4_t *qcp_r, const vfloat32m8_t *qcp_a0, size_t qcp_a1)
/*@ With (A : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 128 && UShortArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_r@pre->s, 128, app(rv_vfncvt_x_f_16_list(qcp_a1@pre, A), T)) */;
void qcp_p_vfredmax_vs_f32m8_f32m1(vfloat32m1_t *qcp_r, const vfloat32m8_t *qcp_a0, const vfloat32m1_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z) (B : list Z) (vf : Z -> Z)
    Require 0 < qcp_a2 && vsl_ok(128, vf) &&
            UIntArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a0->s, 128, V) * UIntArray::full(qcp_a1->s, 16, B)
    Ensure exists T, Zlength(T) == 16 - 1 &&
           UIntArray::full(qcp_a0@pre->s, 128, V) * UIntArray::full(qcp_a1@pre->s, 16, B) *
           UIntArray::full(qcp_r@pre->s, 16, cons(rv_vfredmax_val(vsl_app(vf, qcp_a2@pre), V, Znth(0, B, 0)), T)) */;
void qcp_p_vfrsub_vf_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfrsub_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfsgnj_vv_f32m8_mu(vfloat32m8_t *qcp_r, const vbool4_t *qcp_a0, const vfloat32m8_t *qcp_a1, const vfloat32m8_t *qcp_a2, const vfloat32m8_t *qcp_a3, size_t qcp_a4)
/*@ With (M : list Z) (A : list Z) (B : list Z)
    Require qcp_a1 == qcp_a3 && 0 <= qcp_a4 && qcp_a4 <= 128 &&
      UCharArray::full(qcp_a0->s, 128, M) * UIntArray::full(qcp_a3->s, 128, A) *
      UIntArray::full(qcp_a2->s, 128, B) * UIntArray::undef_full(qcp_r->s, 128)
    Ensure exists T, Zlength(T) == 128 - qcp_a4@pre &&
      UCharArray::full(qcp_a0@pre->s, 128, M) * UIntArray::full(qcp_a3@pre->s, 128, A) *
      UIntArray::full(qcp_a2@pre->s, 128, B) *
      UIntArray::full(qcp_r@pre->s, 128, app(rv_vfsgnj_mu_list(qcp_a4@pre, M, A, B), T)) */;
void qcp_p_vfslide1down_vf_f32m1(vfloat32m1_t *qcp_r, const vfloat32m1_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 16 && UIntArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a0->s, 16, A)
    Ensure exists T, Zlength(T) == 16 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 16, A) * UIntArray::full(qcp_r@pre->s, 16, app(rv_vfslide1down_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfslide1down_vf_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfslide1down_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfslide1up_vf_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfslide1up_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfslide1up_vf_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfslide1up_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfsub_vf_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vfsub_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vfsub_vv_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A) * UIntArray::full(qcp_a1->s, 64, B)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_a1@pre->s, 64, B) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vfsub_vv_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vget_v_f32m1x6_f32m1(vfloat32m1_t *qcp_r, const vfloat32m1x6_t *qcp_a0, size_t qcp_a1)
/*@ With (T : list Z)
    Require 0 <= qcp_a1 && qcp_a1 < 6 && UIntArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a0->s, 96, T)
    Ensure UIntArray::full(qcp_a0@pre->s, 96, T) * UIntArray::full(qcp_r@pre->s, 16, rv_vget_list(16, qcp_a1@pre, T)) */;
void qcp_p_vget_v_u32m2x2_u32m2(vuint32m2_t *qcp_r, const vuint32m2x2_t *qcp_a0, size_t qcp_a1)
/*@ With (T : list Z)
    Require 0 <= qcp_a1 && qcp_a1 < 2 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 64, T)
    Ensure UIntArray::full(qcp_a0@pre->s, 64, T) * UIntArray::full(qcp_r@pre->s, 32, rv_vget_list(32, qcp_a1@pre, T)) */;
void qcp_p_vget_v_u32m2x3_u32m2(vuint32m2_t *qcp_r, const vuint32m2x3_t *qcp_a0, size_t qcp_a1)
/*@ With (T : list Z)
    Require 0 <= qcp_a1 && qcp_a1 < 3 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 96, T)
    Ensure UIntArray::full(qcp_a0@pre->s, 96, T) * UIntArray::full(qcp_r@pre->s, 32, rv_vget_list(32, qcp_a1@pre, T)) */;
void qcp_p_vget_v_u32m2x4_u32m2(vuint32m2_t *qcp_r, const vuint32m2x4_t *qcp_a0, size_t qcp_a1)
/*@ With (T : list Z)
    Require 0 <= qcp_a1 && qcp_a1 < 4 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 128, T)
    Ensure UIntArray::full(qcp_a0@pre->s, 128, T) * UIntArray::full(qcp_r@pre->s, 32, rv_vget_list(32, qcp_a1@pre, T)) */;
void qcp_p_vid_v_u32m1(vuint32m1_t *qcp_r, size_t qcp_a0)
/*@ Require 0 <= qcp_a0 && qcp_a0 <= 16 && UIntArray::undef_full(qcp_r->s, 16)
    Ensure exists T, Zlength(T) == 16 - qcp_a0@pre &&
           UIntArray::full(qcp_r@pre->s, 16, app(rv_vid_list(qcp_a0@pre), T)) */;
void qcp_p_vle32_v_f32m1(vfloat32m1_t *qcp_r, const float *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list fp32)
    Require 0 <= qcp_a1 && qcp_a1 <= 16 && b <= (size_t)qcp_a0 && ((size_t)qcp_a0 - b) % 4 == 0 &&
            ((size_t)qcp_a0 - b) / 4 + qcp_a1 <= n && FloatArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, 16)
    Ensure exists T, Zlength(T) == 16 - qcp_a1@pre &&
           FloatArray::full(b, n, L) *
           UIntArray::full(qcp_r@pre->s, 16, app(rv_vle_f32_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b) / 4, n, L)), T)) */;
void qcp_p_vle32_v_f32m2(vfloat32m2_t *qcp_r, const float *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list fp32)
    Require 0 <= qcp_a1 && qcp_a1 <= 32 && b <= (size_t)qcp_a0 && ((size_t)qcp_a0 - b) % 4 == 0 &&
            ((size_t)qcp_a0 - b) / 4 + qcp_a1 <= n && FloatArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, 32)
    Ensure exists T, Zlength(T) == 32 - qcp_a1@pre &&
           FloatArray::full(b, n, L) *
           UIntArray::full(qcp_r@pre->s, 32, app(rv_vle_f32_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b) / 4, n, L)), T)) */;
void qcp_p_vle32_v_f32m4(vfloat32m4_t *qcp_r, const float *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list fp32)
    Require 0 <= qcp_a1 && qcp_a1 <= 64 && b <= (size_t)qcp_a0 && ((size_t)qcp_a0 - b) % 4 == 0 &&
            ((size_t)qcp_a0 - b) / 4 + qcp_a1 <= n && FloatArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, 64)
    Ensure exists T, Zlength(T) == 64 - qcp_a1@pre &&
           FloatArray::full(b, n, L) *
           UIntArray::full(qcp_r@pre->s, 64, app(rv_vle_f32_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b) / 4, n, L)), T)) */;
void qcp_p_vle32_v_f32m8(vfloat32m8_t *qcp_r, const float *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list fp32)
    Require 0 <= qcp_a1 && qcp_a1 <= 128 && b <= (size_t)qcp_a0 && ((size_t)qcp_a0 - b) % 4 == 0 &&
            ((size_t)qcp_a0 - b) / 4 + qcp_a1 <= n && FloatArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, 128)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           FloatArray::full(b, n, L) *
           UIntArray::full(qcp_r@pre->s, 128, app(rv_vle_f32_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b) / 4, n, L)), T)) */;
void qcp_p_vle32_v_i32m4(vint32m4_t *qcp_r, const int32_t *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 64 && b <= (size_t)qcp_a0 && ((size_t)qcp_a0 - b) % 4 == 0 &&
            ((size_t)qcp_a0 - b) / 4 + qcp_a1 <= n && IntArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, 64)
    Ensure exists T, Zlength(T) == 64 - qcp_a1@pre &&
           IntArray::full(b, n, L) *
           UIntArray::full(qcp_r@pre->s, 64, app(rv_vle_s32_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b) / 4, n, L)), T)) */;
void qcp_p_vle32_v_i32m8(vint32m8_t *qcp_r, const int *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 128 && b <= (size_t)qcp_a0 && ((size_t)qcp_a0 - b) % 4 == 0 &&
            ((size_t)qcp_a0 - b) / 4 + qcp_a1 <= n && IntArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, 128)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           IntArray::full(b, n, L) *
           UIntArray::full(qcp_r@pre->s, 128, app(rv_vle_s32_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b) / 4, n, L)), T)) */;
void qcp_p_vle32_v_u32m1(vuint32m1_t *qcp_r, const uint32_t *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 16 && b <= (size_t)qcp_a0 && ((size_t)qcp_a0 - b) % 4 == 0 &&
            ((size_t)qcp_a0 - b) / 4 + qcp_a1 <= n && UIntArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, 16)
    Ensure exists T, Zlength(T) == 16 - qcp_a1@pre &&
           UIntArray::full(b, n, L) *
           UIntArray::full(qcp_r@pre->s, 16, app(rv_vle_u32_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b) / 4, n, L)), T)) */;
void qcp_p_vle32_v_u32m2(vuint32m2_t *qcp_r, const uint32_t *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 32 && b <= (size_t)qcp_a0 && ((size_t)qcp_a0 - b) % 4 == 0 &&
            ((size_t)qcp_a0 - b) / 4 + qcp_a1 <= n && UIntArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, 32)
    Ensure exists T, Zlength(T) == 32 - qcp_a1@pre &&
           UIntArray::full(b, n, L) *
           UIntArray::full(qcp_r@pre->s, 32, app(rv_vle_u32_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b) / 4, n, L)), T)) */;
void qcp_p_vle32_v_u32m8(vuint32m8_t *qcp_r, const uint32_t *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 128 && b <= (size_t)qcp_a0 && ((size_t)qcp_a0 - b) % 4 == 0 &&
            ((size_t)qcp_a0 - b) / 4 + qcp_a1 <= n && UIntArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, 128)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UIntArray::full(b, n, L) *
           UIntArray::full(qcp_r@pre->s, 128, app(rv_vle_u32_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b) / 4, n, L)), T)) */;
void qcp_p_vle8_v_i8m1(vint8m1_t *qcp_r, const signed char *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 64 && b <= (size_t)qcp_a0 &&
            ((size_t)qcp_a0 - b) + qcp_a1 <= n && CharArray::full(b, n, L) * UCharArray::undef_full(qcp_r->s, 64)
    Ensure exists T, Zlength(T) == 64 - qcp_a1@pre &&
           CharArray::full(b, n, L) *
           UCharArray::full(qcp_r@pre->s, 64, app(rv_vle_s8_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b), n, L)), T)) */;
void qcp_p_vle8_v_i8m2(vint8m2_t *qcp_r, const int8_t *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 128 && b <= (size_t)qcp_a0 &&
            ((size_t)qcp_a0 - b) + qcp_a1 <= n && CharArray::full(b, n, L) * UCharArray::undef_full(qcp_r->s, 128)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           CharArray::full(b, n, L) *
           UCharArray::full(qcp_r@pre->s, 128, app(rv_vle_s8_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b), n, L)), T)) */;
void qcp_p_vle8_v_i8m4(vint8m4_t *qcp_r, const int8_t *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 256 && b <= (size_t)qcp_a0 &&
            ((size_t)qcp_a0 - b) + qcp_a1 <= n && CharArray::full(b, n, L) * UCharArray::undef_full(qcp_r->s, 256)
    Ensure exists T, Zlength(T) == 256 - qcp_a1@pre &&
           CharArray::full(b, n, L) *
           UCharArray::full(qcp_r@pre->s, 256, app(rv_vle_s8_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b), n, L)), T)) */;
void qcp_p_vle8_v_i8m8(vint8m8_t *qcp_r, const int8_t *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 512 && b <= (size_t)qcp_a0 &&
            ((size_t)qcp_a0 - b) + qcp_a1 <= n && CharArray::full(b, n, L) * UCharArray::undef_full(qcp_r->s, 512)
    Ensure exists T, Zlength(T) == 512 - qcp_a1@pre &&
           CharArray::full(b, n, L) *
           UCharArray::full(qcp_r@pre->s, 512, app(rv_vle_s8_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b), n, L)), T)) */;
void qcp_p_vle8_v_u8m1(vuint8m1_t *qcp_r, const unsigned char *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 64 && b <= (size_t)qcp_a0 &&
            ((size_t)qcp_a0 - b) + qcp_a1 <= n && UCharArray::full(b, n, L) * UCharArray::undef_full(qcp_r->s, 64)
    Ensure exists T, Zlength(T) == 64 - qcp_a1@pre &&
           UCharArray::full(b, n, L) *
           UCharArray::full(qcp_r@pre->s, 64, app(rv_vle_u8_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b), n, L)), T)) */;
void qcp_p_vle8_v_u8m2(vuint8m2_t *qcp_r, const uint8_t *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 128 && b <= (size_t)qcp_a0 &&
            ((size_t)qcp_a0 - b) + qcp_a1 <= n && UCharArray::full(b, n, L) * UCharArray::undef_full(qcp_r->s, 128)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UCharArray::full(b, n, L) *
           UCharArray::full(qcp_r@pre->s, 128, app(rv_vle_u8_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b), n, L)), T)) */;
void qcp_p_vle8_v_u8m8(vuint8m8_t *qcp_r, const uint8_t *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 512 && b <= (size_t)qcp_a0 &&
            ((size_t)qcp_a0 - b) + qcp_a1 <= n && UCharArray::full(b, n, L) * UCharArray::undef_full(qcp_r->s, 512)
    Ensure exists T, Zlength(T) == 512 - qcp_a1@pre &&
           UCharArray::full(b, n, L) *
           UCharArray::full(qcp_r@pre->s, 512, app(rv_vle_u8_list(qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b), n, L)), T)) */;
void qcp_p_vlse32_v_u32m2(vuint32m2_t *qcp_r, const uint32_t *qcp_a0, long long qcp_a1, size_t qcp_a2)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && b <= (size_t)qcp_a0 && (size_t)qcp_a0 + rv_stride_width(1, qcp_a2) <= b + 4*n && b <= (size_t)qcp_a0 + rv_stride_last(qcp_a2, qcp_a1) && (size_t)qcp_a0 + rv_stride_last(qcp_a2, qcp_a1) + rv_stride_width(1, qcp_a2) <= b + 4*n &&
      UIntArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, 32)
    Ensure exists T, Zlength(T) == 1 * (32 - qcp_a2@pre) &&
      UIntArray::full(b, n, L) * UIntArray::full(qcp_r@pre->s, 32,
        rv_strided_tuple(1, 32, qcp_a2@pre, (size_t)qcp_a0@pre - b, qcp_a1@pre, L, T)) */;
void qcp_p_vlseg6e32_v_f32m1x6(vfloat32m1x6_t *qcp_r, const float *qcp_a0, size_t qcp_a1)
/*@ With (b : Z) (n : Z) (L : list fp32)
    Require 0 <= qcp_a1 && qcp_a1 <= 16 && b <= (size_t)qcp_a0 && ((size_t)qcp_a0 - b) % 4 == 0 &&
            ((size_t)qcp_a0 - b) / 4 + 6 * qcp_a1 <= n && FloatArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, 96)
    Ensure exists T, Zlength(T) == 6 * (16 - qcp_a1@pre) &&
           FloatArray::full(b, n, L) *
           UIntArray::full(qcp_r@pre->s, 96, rv_vlseg6_list(16, qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b) / 4, n, L), T)) */;
void qcp_p_vlsseg2e32_v_u32m2x2(vuint32m2x2_t *qcp_r, const uint32_t *qcp_a0, long long qcp_a1, size_t qcp_a2)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && b <= (size_t)qcp_a0 && (size_t)qcp_a0 + rv_stride_width(2, qcp_a2) <= b + 4*n && b <= (size_t)qcp_a0 + rv_stride_last(qcp_a2, qcp_a1) && (size_t)qcp_a0 + rv_stride_last(qcp_a2, qcp_a1) + rv_stride_width(2, qcp_a2) <= b + 4*n &&
      UIntArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, 64)
    Ensure exists T, Zlength(T) == 2 * (32 - qcp_a2@pre) &&
      UIntArray::full(b, n, L) * UIntArray::full(qcp_r@pre->s, 64,
        rv_strided_tuple(2, 32, qcp_a2@pre, (size_t)qcp_a0@pre - b, qcp_a1@pre, L, T)) */;
void qcp_p_vlsseg3e32_v_u32m2x3(vuint32m2x3_t *qcp_r, const uint32_t *qcp_a0, long long qcp_a1, size_t qcp_a2)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && b <= (size_t)qcp_a0 && (size_t)qcp_a0 + rv_stride_width(3, qcp_a2) <= b + 4*n && b <= (size_t)qcp_a0 + rv_stride_last(qcp_a2, qcp_a1) && (size_t)qcp_a0 + rv_stride_last(qcp_a2, qcp_a1) + rv_stride_width(3, qcp_a2) <= b + 4*n &&
      UIntArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, 96)
    Ensure exists T, Zlength(T) == 3 * (32 - qcp_a2@pre) &&
      UIntArray::full(b, n, L) * UIntArray::full(qcp_r@pre->s, 96,
        rv_strided_tuple(3, 32, qcp_a2@pre, (size_t)qcp_a0@pre - b, qcp_a1@pre, L, T)) */;
void qcp_p_vlsseg4e32_v_u32m2x4(vuint32m2x4_t *qcp_r, const uint32_t *qcp_a0, long long qcp_a1, size_t qcp_a2)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && b <= (size_t)qcp_a0 && (size_t)qcp_a0 + rv_stride_width(4, qcp_a2) <= b + 4*n && b <= (size_t)qcp_a0 + rv_stride_last(qcp_a2, qcp_a1) && (size_t)qcp_a0 + rv_stride_last(qcp_a2, qcp_a1) + rv_stride_width(4, qcp_a2) <= b + 4*n &&
      UIntArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, 128)
    Ensure exists T, Zlength(T) == 4 * (32 - qcp_a2@pre) &&
      UIntArray::full(b, n, L) * UIntArray::full(qcp_r@pre->s, 128,
        rv_strided_tuple(4, 32, qcp_a2@pre, (size_t)qcp_a0@pre - b, qcp_a1@pre, L, T)) */;
void qcp_p_vluxei8_v_u8m8(vuint8m8_t *qcp_r, const uint8_t *qcp_a0, const vuint8m8_t *qcp_a1, size_t qcp_a2)
/*@ With (b : Z) (n : Z) (TB : list Z) (X : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 512 && b <= (size_t)qcp_a0 &&
            ((size_t)qcp_a0 - b) + 256 <= n &&
            UCharArray::full(b, n, TB) * UCharArray::full(qcp_a1->s, 512, X) * UCharArray::undef_full(qcp_r->s, 512)
    Ensure exists T, Zlength(T) == 512 - qcp_a2@pre &&
           UCharArray::full(b, n, TB) * UCharArray::full(qcp_a1@pre->s, 512, X) *
           UCharArray::full(qcp_r@pre->s, 512, app(rv_vluxei8_list(qcp_a2@pre, sublist((size_t)qcp_a0@pre - b, n, TB), X), T)) */;
void qcp_p_vmacc_vx_i32m8(vint32m8_t *qcp_r, const vint32m8_t *qcp_a0, int qcp_a1, const vint32m8_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A) * UIntArray::full(qcp_a2->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_a2@pre->s, 128, B) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vmacc32_list(qcp_a3@pre, A, B, qcp_a1@pre), T)) */;
void qcp_p_vmadd_vx_i32m8(vint32m8_t *qcp_r, const vint32m8_t *qcp_a0, int qcp_a1, const vint32m8_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A) * UIntArray::full(qcp_a2->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_a2@pre->s, 128, B) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vmadd32_list(qcp_a3@pre, A, B, qcp_a1@pre), T)) */;
void qcp_p_vmand_mm_b32(vbool32_t *qcp_r, const vbool32_t *qcp_a0, const vbool32_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 16 && UCharArray::undef_full(qcp_r->s, 16) * UCharArray::full(qcp_a0->s, 16, A) * UCharArray::full(qcp_a1->s, 16, B)
    Ensure exists T, Zlength(T) == 16 - qcp_a2@pre &&
           UCharArray::full(qcp_a0@pre->s, 16, A) * UCharArray::full(qcp_a1@pre->s, 16, B) * UCharArray::full(qcp_r@pre->s, 16, app(rv_vmand_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vmax_vv_i8m8_tu(vint8m8_t *qcp_r, const vint8m8_t *qcp_a0, const vint8m8_t *qcp_a1, const vint8m8_t *qcp_a2, size_t qcp_a3)
/*@ With (M : list Z) (Y : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a3 && qcp_a3 <= 512 &&
            UCharArray::undef_full(qcp_r->s, 512) * UCharArray::full(qcp_a1->s, 512, M) * UCharArray::full(qcp_a2->s, 512, Y)
    Ensure UCharArray::full(qcp_a1@pre->s, 512, M) * UCharArray::full(qcp_a2@pre->s, 512, Y) *
           UCharArray::full(qcp_r@pre->s, 512, rv_vmax_s8_tu_list(qcp_a3@pre, M, Y)) */;
void qcp_p_vmax_vx_i16m4(vint16m4_t *qcp_r, const vint16m4_t *qcp_a0, short qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UShortArray::undef_full(qcp_r->s, 128) * UShortArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UShortArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_r@pre->s, 128, app(rv_vmax_s16_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vmax_vx_i8m2(vint8m2_t *qcp_r, const vint8m2_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UCharArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UCharArray::full(qcp_a0@pre->s, 128, A) * UCharArray::full(qcp_r@pre->s, 128, app(rv_vmax_s8_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vmaxu_vv_u8m8_tu(vuint8m8_t *qcp_r, const vuint8m8_t *qcp_a0, const vuint8m8_t *qcp_a1, const vuint8m8_t *qcp_a2, size_t qcp_a3)
/*@ With (M : list Z) (Y : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a3 && qcp_a3 <= 512 &&
            UCharArray::undef_full(qcp_r->s, 512) * UCharArray::full(qcp_a1->s, 512, M) * UCharArray::full(qcp_a2->s, 512, Y)
    Ensure UCharArray::full(qcp_a1@pre->s, 512, M) * UCharArray::full(qcp_a2@pre->s, 512, Y) *
           UCharArray::full(qcp_r@pre->s, 512, rv_vmax_u8_tu_list(qcp_a3@pre, M, Y)) */;
void qcp_p_vmaxu_vx_u32m8(vuint32m8_t *qcp_r, const vuint32m8_t *qcp_a0, unsigned int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vmax_u32_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vmaxu_vx_u8m2(vuint8m2_t *qcp_r, const vuint8m2_t *qcp_a0, unsigned char qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UCharArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UCharArray::full(qcp_a0@pre->s, 128, A) * UCharArray::full(qcp_r@pre->s, 128, app(rv_vmax_u8_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vmerge_vvm_f32m1(vfloat32m1_t *qcp_r, const vfloat32m1_t *qcp_a0, const vfloat32m1_t *qcp_a1, const vbool32_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z) (C : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 16 && UIntArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a0->s, 16, A) * UIntArray::full(qcp_a1->s, 16, B) * UCharArray::full(qcp_a2->s, 16, C)
    Ensure exists T, Zlength(T) == 16 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 16, A) * UIntArray::full(qcp_a1@pre->s, 16, B) * UCharArray::full(qcp_a2@pre->s, 16, C) * UIntArray::full(qcp_r@pre->s, 16, app(rv_vmerge_vvm_list(qcp_a3@pre, A, B, C), T)) */;
void qcp_p_vmerge_vvm_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, const vfloat32m2_t *qcp_a1, const vbool16_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z) (C : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A) * UIntArray::full(qcp_a1->s, 32, B) * UCharArray::full(qcp_a2->s, 32, C)
    Ensure exists T, Zlength(T) == 32 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_a1@pre->s, 32, B) * UCharArray::full(qcp_a2@pre->s, 32, C) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vmerge_vvm_list(qcp_a3@pre, A, B, C), T)) */;
void qcp_p_vmerge_vvm_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, const vbool8_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z) (C : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A) * UIntArray::full(qcp_a1->s, 64, B) * UCharArray::full(qcp_a2->s, 64, C)
    Ensure exists T, Zlength(T) == 64 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_a1@pre->s, 64, B) * UCharArray::full(qcp_a2@pre->s, 64, C) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vmerge_vvm_list(qcp_a3@pre, A, B, C), T)) */;
void qcp_p_vmerge_vvm_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, const vfloat32m8_t *qcp_a1, const vbool4_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z) (C : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A) * UIntArray::full(qcp_a1->s, 128, B) * UCharArray::full(qcp_a2->s, 128, C)
    Ensure exists T, Zlength(T) == 128 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_a1@pre->s, 128, B) * UCharArray::full(qcp_a2@pre->s, 128, C) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vmerge_vvm_list(qcp_a3@pre, A, B, C), T)) */;
void qcp_p_vmerge_vvm_i32m4(vint32m4_t *qcp_r, const vint32m4_t *qcp_a0, const vint32m4_t *qcp_a1, const vbool8_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z) (C : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A) * UIntArray::full(qcp_a1->s, 64, B) * UCharArray::full(qcp_a2->s, 64, C)
    Ensure exists T, Zlength(T) == 64 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_a1@pre->s, 64, B) * UCharArray::full(qcp_a2@pre->s, 64, C) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vmerge_vvm_list(qcp_a3@pre, A, B, C), T)) */;
void qcp_p_vmerge_vxm_i16m8(vint16m8_t *qcp_r, const vint16m8_t *qcp_a0, short qcp_a1, const vbool2_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 256 && UShortArray::undef_full(qcp_r->s, 256) * UShortArray::full(qcp_a0->s, 256, A) * UCharArray::full(qcp_a2->s, 256, B)
    Ensure exists T, Zlength(T) == 256 - qcp_a3@pre &&
           UShortArray::full(qcp_a0@pre->s, 256, A) * UCharArray::full(qcp_a2@pre->s, 256, B) * UShortArray::full(qcp_r@pre->s, 256, app(rv_vmerge_vxm16_list(qcp_a3@pre, A, qcp_a1@pre, B), T)) */;
void qcp_p_vmerge_vxm_u32m8(vuint32m8_t *qcp_r, const vuint32m8_t *qcp_a0, unsigned int qcp_a1, const vbool4_t *qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A) * UCharArray::full(qcp_a2->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UCharArray::full(qcp_a2@pre->s, 128, B) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vmerge_vxm_list(qcp_a3@pre, A, qcp_a1@pre, B), T)) */;
void qcp_p_vmfeq_vv_f32m1_b32(vbool32_t *qcp_r, const vfloat32m1_t *qcp_a0, const vfloat32m1_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a2 && qcp_a2 <= 16 &&
            UCharArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a1->s, 16, A)
    Ensure exists T, Zlength(T) == 16 - qcp_a2@pre &&
           UIntArray::full(qcp_a1@pre->s, 16, A) *
           UCharArray::full(qcp_r@pre->s, 16, app(rv_vmfeq_vv_list(qcp_a2@pre, A, A), T)) */;
void qcp_p_vmfeq_vv_f32m2_b16(vbool16_t *qcp_r, const vfloat32m2_t *qcp_a0, const vfloat32m2_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a2 && qcp_a2 <= 32 &&
            UCharArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a1->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a1@pre->s, 32, A) *
           UCharArray::full(qcp_r@pre->s, 32, app(rv_vmfeq_vv_list(qcp_a2@pre, A, A), T)) */;
void qcp_p_vmfeq_vv_f32m4_b8(vbool8_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a2 && qcp_a2 <= 64 &&
            UCharArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a1->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a1@pre->s, 64, A) *
           UCharArray::full(qcp_r@pre->s, 64, app(rv_vmfeq_vv_list(qcp_a2@pre, A, A), T)) */;
void qcp_p_vmfeq_vv_f32m8_b4(vbool4_t *qcp_r, const vfloat32m8_t *qcp_a0, const vfloat32m8_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a2 && qcp_a2 <= 128 &&
            UCharArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a1->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a1@pre->s, 128, A) *
           UCharArray::full(qcp_r@pre->s, 128, app(rv_vmfeq_vv_list(qcp_a2@pre, A, A), T)) */;
void qcp_p_vmfgt_vv_f32m8_b4(vbool4_t *qcp_r, const vfloat32m8_t *qcp_a0, const vfloat32m8_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UCharArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A) * UIntArray::full(qcp_a1->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_a1@pre->s, 128, B) * UCharArray::full(qcp_r@pre->s, 128, app(rv_vmfgt_vv_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vmflt_vf_f32m2_b16(vbool16_t *qcp_r, const vfloat32m2_t *qcp_a0, float qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UCharArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UCharArray::full(qcp_r@pre->s, 32, app(rv_vmflt_vf_list(qcp_a2@pre, A, bits32(qcp_a1@pre)), T)) */;
void qcp_p_vmfne_vv_f32m1_b32(vbool32_t *qcp_r, const vfloat32m1_t *qcp_a0, const vfloat32m1_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a2 && qcp_a2 <= 16 &&
            UCharArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a1->s, 16, A)
    Ensure exists T, Zlength(T) == 16 - qcp_a2@pre &&
           UIntArray::full(qcp_a1@pre->s, 16, A) *
           UCharArray::full(qcp_r@pre->s, 16, app(rv_vmfne_vv_list(qcp_a2@pre, A, A), T)) */;
void qcp_p_vmfne_vv_f32m2_b16(vbool16_t *qcp_r, const vfloat32m2_t *qcp_a0, const vfloat32m2_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a2 && qcp_a2 <= 32 &&
            UCharArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a1->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a1@pre->s, 32, A) *
           UCharArray::full(qcp_r@pre->s, 32, app(rv_vmfne_vv_list(qcp_a2@pre, A, A), T)) */;
void qcp_p_vmfne_vv_f32m4_b8(vbool8_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a2 && qcp_a2 <= 64 &&
            UCharArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a1->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a1@pre->s, 64, A) *
           UCharArray::full(qcp_r@pre->s, 64, app(rv_vmfne_vv_list(qcp_a2@pre, A, A), T)) */;
void qcp_p_vmfne_vv_f32m8_b4(vbool4_t *qcp_r, const vfloat32m8_t *qcp_a0, const vfloat32m8_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a2 && qcp_a2 <= 128 &&
            UCharArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a1->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a1@pre->s, 128, A) *
           UCharArray::full(qcp_r@pre->s, 128, app(rv_vmfne_vv_list(qcp_a2@pre, A, A), T)) */;
void qcp_p_vmin_vv_i8m8_tu(vint8m8_t *qcp_r, const vint8m8_t *qcp_a0, const vint8m8_t *qcp_a1, const vint8m8_t *qcp_a2, size_t qcp_a3)
/*@ With (M : list Z) (Y : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a3 && qcp_a3 <= 512 &&
            UCharArray::undef_full(qcp_r->s, 512) * UCharArray::full(qcp_a1->s, 512, M) * UCharArray::full(qcp_a2->s, 512, Y)
    Ensure UCharArray::full(qcp_a1@pre->s, 512, M) * UCharArray::full(qcp_a2@pre->s, 512, Y) *
           UCharArray::full(qcp_r@pre->s, 512, rv_vmin_s8_tu_list(qcp_a3@pre, M, Y)) */;
void qcp_p_vmin_vx_i8m2(vint8m2_t *qcp_r, const vint8m2_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UCharArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UCharArray::full(qcp_a0@pre->s, 128, A) * UCharArray::full(qcp_r@pre->s, 128, app(rv_vmin_s8_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vminu_vv_u8m8_tu(vuint8m8_t *qcp_r, const vuint8m8_t *qcp_a0, const vuint8m8_t *qcp_a1, const vuint8m8_t *qcp_a2, size_t qcp_a3)
/*@ With (M : list Z) (Y : list Z)
    Require qcp_a0 == qcp_a1 && 0 <= qcp_a3 && qcp_a3 <= 512 &&
            UCharArray::undef_full(qcp_r->s, 512) * UCharArray::full(qcp_a1->s, 512, M) * UCharArray::full(qcp_a2->s, 512, Y)
    Ensure UCharArray::full(qcp_a1@pre->s, 512, M) * UCharArray::full(qcp_a2@pre->s, 512, Y) *
           UCharArray::full(qcp_r@pre->s, 512, rv_vmin_u8_tu_list(qcp_a3@pre, M, Y)) */;
void qcp_p_vminu_vx_u8m2(vuint8m2_t *qcp_r, const vuint8m2_t *qcp_a0, unsigned char qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UCharArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UCharArray::full(qcp_a0@pre->s, 128, A) * UCharArray::full(qcp_r@pre->s, 128, app(rv_vmin_u8_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vmsge_vx_i32m1_b32(vbool32_t *qcp_r, const vint32m1_t *qcp_a0, int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 16 && UCharArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a0->s, 16, A)
    Ensure exists T, Zlength(T) == 16 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 16, A) * UCharArray::full(qcp_r@pre->s, 16, app(rv_vmsge_vx_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vmsgt_vx_i8m4_b2(vbool2_t *qcp_r, const vint8m4_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 256 && UCharArray::undef_full(qcp_r->s, 256) * UCharArray::full(qcp_a0->s, 256, A)
    Ensure exists T, Zlength(T) == 256 - qcp_a2@pre &&
           UCharArray::full(qcp_a0@pre->s, 256, A) * UCharArray::full(qcp_r@pre->s, 256, app(rv_vmsgt_s8_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vmsle_vx_i32m8_b4(vbool4_t *qcp_r, const vint32m8_t *qcp_a0, int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UCharArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UCharArray::full(qcp_r@pre->s, 128, app(rv_vmsle_s32_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vmslt_vx_i32m1_b32(vbool32_t *qcp_r, const vint32m1_t *qcp_a0, int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 16 && UCharArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a0->s, 16, A)
    Ensure exists T, Zlength(T) == 16 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 16, A) * UCharArray::full(qcp_r@pre->s, 16, app(rv_vmslt_vx_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vmslt_vx_i32m2_b16(vbool16_t *qcp_r, const vint32m2_t *qcp_a0, int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UCharArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UCharArray::full(qcp_r@pre->s, 32, app(rv_vmslt_vx_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vmslt_vx_i32m4_b8(vbool8_t *qcp_r, const vint32m4_t *qcp_a0, int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UCharArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UCharArray::full(qcp_r@pre->s, 64, app(rv_vmslt_vx_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vmul_vv_i32m4(vint32m4_t *qcp_r, const vint32m4_t *qcp_a0, const vint32m4_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A) * UIntArray::full(qcp_a1->s, 64, B)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_a1@pre->s, 64, B) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vmul_vv_i32_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vmul_vx_i32m4(vint32m4_t *qcp_r, const vint32m4_t *qcp_a0, int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vmul_vx_i32_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vmul_vx_u32m1(vuint32m1_t *qcp_r, const vuint32m1_t *qcp_a0, unsigned int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 16 && UIntArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a0->s, 16, A)
    Ensure exists T, Zlength(T) == 16 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 16, A) * UIntArray::full(qcp_r@pre->s, 16, app(rv_vmul_vx_i32_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vmv_v_x_i16m4(vint16m4_t *qcp_r, short qcp_a0, size_t qcp_a1)
/*@ Require 0 <= qcp_a1 && qcp_a1 <= 128 && UShortArray::undef_full(qcp_r->s, 128)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UShortArray::full(qcp_r@pre->s, 128, app(rv_vmv_v_x_u16_list(qcp_a1@pre, qcp_a0@pre), T)) */;
void qcp_p_vmv_v_x_i16m8(vint16m8_t *qcp_r, short qcp_a0, size_t qcp_a1)
/*@ Require 0 <= qcp_a1 && qcp_a1 <= 256 && UShortArray::undef_full(qcp_r->s, 256)
    Ensure exists T, Zlength(T) == 256 - qcp_a1@pre &&
           UShortArray::full(qcp_r@pre->s, 256, app(rv_vmv_v_x_u16_list(qcp_a1@pre, qcp_a0@pre), T)) */;
void qcp_p_vmv_v_x_i32m8(vint32m8_t *qcp_r, int qcp_a0, size_t qcp_a1)
/*@ Require 0 <= qcp_a1 && qcp_a1 <= 128 && UIntArray::undef_full(qcp_r->s, 128)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UIntArray::full(qcp_r@pre->s, 128, app(rv_vmv_v_x_u32_list(qcp_a1@pre, qcp_a0@pre), T)) */;
void qcp_p_vmv_v_x_u16m4(vuint16m4_t *qcp_r, unsigned short qcp_a0, size_t qcp_a1)
/*@ Require 0 <= qcp_a1 && qcp_a1 <= 128 && UShortArray::undef_full(qcp_r->s, 128)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UShortArray::full(qcp_r@pre->s, 128, app(rv_vmv_v_x_u16_list(qcp_a1@pre, qcp_a0@pre), T)) */;
void qcp_p_vmv_v_x_u32m1(vuint32m1_t *qcp_r, unsigned int qcp_a0, size_t qcp_a1)
/*@ Require 0 <= qcp_a1 && qcp_a1 <= 16 && UIntArray::undef_full(qcp_r->s, 16)
    Ensure exists T, Zlength(T) == 16 - qcp_a1@pre &&
           UIntArray::full(qcp_r@pre->s, 16, app(rv_vmv_v_x_u32_list(qcp_a1@pre, qcp_a0@pre), T)) */;
void qcp_p_vmv_v_x_u32m2(vuint32m2_t *qcp_r, unsigned int qcp_a0, size_t qcp_a1)
/*@ Require 0 <= qcp_a1 && qcp_a1 <= 32 && UIntArray::undef_full(qcp_r->s, 32)
    Ensure exists T, Zlength(T) == 32 - qcp_a1@pre &&
           UIntArray::full(qcp_r@pre->s, 32, app(rv_vmv_v_x_u32_list(qcp_a1@pre, qcp_a0@pre), T)) */;
void qcp_p_vmv_v_x_u32m8(vuint32m8_t *qcp_r, unsigned int qcp_a0, size_t qcp_a1)
/*@ Require 0 <= qcp_a1 && qcp_a1 <= 128 && UIntArray::undef_full(qcp_r->s, 128)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UIntArray::full(qcp_r@pre->s, 128, app(rv_vmv_v_x_u32_list(qcp_a1@pre, qcp_a0@pre), T)) */;
signed char qcp_p_vmv_x_s_i8m1_i8(const vint8m1_t *qcp_a0)
/*@ With (B : list Z)
    Require UCharArray::full(qcp_a0->s, 64, B)
    Ensure __return == rv_vmv_x_s_s8(B) && UCharArray::full(qcp_a0@pre->s, 64, B) */;
unsigned char qcp_p_vmv_x_s_u8m1_u8(const vuint8m1_t *qcp_a0)
/*@ With (B : list Z)
    Require UCharArray::full(qcp_a0->s, 64, B)
    Ensure __return == rv_vmv_x_s_u8(B) && UCharArray::full(qcp_a0@pre->s, 64, B) */;
void qcp_p_vnclip_wx_i16m2(vint16m2_t *qcp_r, const vint32m4_t *qcp_a0, size_t qcp_a1, size_t qcp_a2, size_t qcp_a3)
/*@ With (A : list Z)
    Require qcp_a1 == 0 && 0 <= qcp_a2 && qcp_a2 <= 3 && 0 <= qcp_a3 && qcp_a3 <= 64 && UShortArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UShortArray::full(qcp_r@pre->s, 64, app(rv_vnclip_32_16_list(qcp_a3@pre, A), T)) */;
void qcp_p_vnclip_wx_i16m4(vint16m4_t *qcp_r, const vint32m8_t *qcp_a0, size_t qcp_a1, size_t qcp_a2, size_t qcp_a3)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 3 && 0 <= qcp_a3 && qcp_a3 <= 128 && UShortArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a3@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_r@pre->s, 128, app(rv_vnclip_32_16_general_list(qcp_a3@pre, A, qcp_a1@pre, qcp_a2@pre), T)) */;
void qcp_p_vnclip_wx_i8m1(vint8m1_t *qcp_r, const vint16m2_t *qcp_a0, size_t qcp_a1, size_t qcp_a2, size_t qcp_a3)
/*@ With (A : list Z)
    Require qcp_a1 == 0 && 0 <= qcp_a2 && qcp_a2 <= 3 && 0 <= qcp_a3 && qcp_a3 <= 64 && UCharArray::undef_full(qcp_r->s, 64) * UShortArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a3@pre &&
           UShortArray::full(qcp_a0@pre->s, 64, A) * UCharArray::full(qcp_r@pre->s, 64, app(rv_vnclip_16_8_list(qcp_a3@pre, A), T)) */;
void qcp_p_vnclip_wx_i8m2(vint8m2_t *qcp_r, const vint16m4_t *qcp_a0, size_t qcp_a1, size_t qcp_a2, size_t qcp_a3)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 3 && 0 <= qcp_a3 && qcp_a3 <= 128 && UCharArray::undef_full(qcp_r->s, 128) * UShortArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a3@pre &&
           UShortArray::full(qcp_a0@pre->s, 128, A) * UCharArray::full(qcp_r@pre->s, 128, app(rv_vnclip_16_8_general_list(qcp_a3@pre, A, qcp_a1@pre, qcp_a2@pre), T)) */;
void qcp_p_vnclip_wx_i8m4(vint8m4_t *qcp_r, const vint16m8_t *qcp_a0, size_t qcp_a1, size_t qcp_a2, size_t qcp_a3)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 3 && 0 <= qcp_a3 && qcp_a3 <= 256 && UCharArray::undef_full(qcp_r->s, 256) * UShortArray::full(qcp_a0->s, 256, A)
    Ensure exists T, Zlength(T) == 256 - qcp_a3@pre &&
           UShortArray::full(qcp_a0@pre->s, 256, A) * UCharArray::full(qcp_r@pre->s, 256, app(rv_vnclip_16_8_general_list(qcp_a3@pre, A, qcp_a1@pre, qcp_a2@pre), T)) */;
void qcp_p_vnclipu_wx_u8m2(vuint8m2_t *qcp_r, const vuint16m4_t *qcp_a0, size_t qcp_a1, size_t qcp_a2, size_t qcp_a3)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 3 && 0 <= qcp_a3 && qcp_a3 <= 128 && UCharArray::undef_full(qcp_r->s, 128) * UShortArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a3@pre &&
           UShortArray::full(qcp_a0@pre->s, 128, A) * UCharArray::full(qcp_r@pre->s, 128, app(rv_vnclipu_16_8_general_list(qcp_a3@pre, A, qcp_a1@pre, qcp_a2@pre), T)) */;
void qcp_p_vncvt_x_x_w_i16m1(vint16m1_t *qcp_r, const vint32m2_t *qcp_a0, size_t qcp_a1)
/*@ With (A : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 32 && UShortArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a1@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UShortArray::full(qcp_r@pre->s, 32, app(rv_vncvt_32_16_list(qcp_a1@pre, A), T)) */;
void qcp_p_vncvt_x_x_w_i8mf2(vint8mf2_t *qcp_r, const vint16m1_t *qcp_a0, size_t qcp_a1)
/*@ With (A : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 32 && UCharArray::undef_full(qcp_r->s, 32) * UShortArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a1@pre &&
           UShortArray::full(qcp_a0@pre->s, 32, A) * UCharArray::full(qcp_r@pre->s, 32, app(rv_vncvt_16_8_list(qcp_a1@pre, A), T)) */;
void qcp_p_vnsra_wx_i16m4(vint16m4_t *qcp_r, const vint32m8_t *qcp_a0, size_t qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UShortArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_r@pre->s, 128, app(rv_vnsra_32_16_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vnsrl_wx_u16m4(vuint16m4_t *qcp_r, const vuint32m8_t *qcp_a0, size_t qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UShortArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_r@pre->s, 128, app(rv_vnsrl_32_16_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vor_vv_u16m4(vuint16m4_t *qcp_r, const vuint16m4_t *qcp_a0, const vuint16m4_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UShortArray::undef_full(qcp_r->s, 128) * UShortArray::full(qcp_a0->s, 128, A) * UShortArray::full(qcp_a1->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UShortArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_a1@pre->s, 128, B) * UShortArray::full(qcp_r@pre->s, 128, app(rv_vor_vv_u16_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vor_vx_u32m2(vuint32m2_t *qcp_r, const vuint32m2_t *qcp_a0, unsigned int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vor_vx_u32_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vredmax(vint8m1_t *qcp_r, const vint8m8_t *qcp_a0, const vint8m1_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z) (B : list Z)
    Require 0 < qcp_a2 && qcp_a2 <= 512 &&
            UCharArray::undef_full(qcp_r->s, 64) * UCharArray::full(qcp_a0->s, 512, V) * UCharArray::full(qcp_a1->s, 64, B)
    Ensure exists T, Zlength(T) == 64 - 1 &&
           UCharArray::full(qcp_a0@pre->s, 512, V) * UCharArray::full(qcp_a1@pre->s, 64, B) *
           UCharArray::full(qcp_r@pre->s, 64, cons(rv_vredmax_s8_val(qcp_a2@pre, V, Znth(0, B, 0)), T)) */;
void qcp_p_vredmaxu(vuint8m1_t *qcp_r, const vuint8m8_t *qcp_a0, const vuint8m1_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z) (B : list Z)
    Require 0 < qcp_a2 && qcp_a2 <= 512 &&
            UCharArray::undef_full(qcp_r->s, 64) * UCharArray::full(qcp_a0->s, 512, V) * UCharArray::full(qcp_a1->s, 64, B)
    Ensure exists T, Zlength(T) == 64 - 1 &&
           UCharArray::full(qcp_a0@pre->s, 512, V) * UCharArray::full(qcp_a1@pre->s, 64, B) *
           UCharArray::full(qcp_r@pre->s, 64, cons(rv_vredmax_u8_val(qcp_a2@pre, V, Znth(0, B, 0)), T)) */;
void qcp_p_vredmin(vint8m1_t *qcp_r, const vint8m8_t *qcp_a0, const vint8m1_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z) (B : list Z)
    Require 0 < qcp_a2 && qcp_a2 <= 512 &&
            UCharArray::undef_full(qcp_r->s, 64) * UCharArray::full(qcp_a0->s, 512, V) * UCharArray::full(qcp_a1->s, 64, B)
    Ensure exists T, Zlength(T) == 64 - 1 &&
           UCharArray::full(qcp_a0@pre->s, 512, V) * UCharArray::full(qcp_a1@pre->s, 64, B) *
           UCharArray::full(qcp_r@pre->s, 64, cons(rv_vredmin_s8_val(qcp_a2@pre, V, Znth(0, B, 0)), T)) */;
void qcp_p_vredminu(vuint8m1_t *qcp_r, const vuint8m8_t *qcp_a0, const vuint8m1_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z) (B : list Z)
    Require 0 < qcp_a2 && qcp_a2 <= 512 &&
            UCharArray::undef_full(qcp_r->s, 64) * UCharArray::full(qcp_a0->s, 512, V) * UCharArray::full(qcp_a1->s, 64, B)
    Ensure exists T, Zlength(T) == 64 - 1 &&
           UCharArray::full(qcp_a0@pre->s, 512, V) * UCharArray::full(qcp_a1@pre->s, 64, B) *
           UCharArray::full(qcp_r@pre->s, 64, cons(rv_vredmin_u8_val(qcp_a2@pre, V, Znth(0, B, 0)), T)) */;
void qcp_p_vreinterpret_v_f32m2_i32m2(vint32m2_t *qcp_r, const vfloat32m2_t *qcp_a0)
/*@ With (A : list Z)
    Require UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, rv_vreinterpret(A)) */;
void qcp_p_vreinterpret_v_f32m2_u32m2(vuint32m2_t *qcp_r, const vfloat32m2_t *qcp_a0)
/*@ With (A : list Z)
    Require UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, rv_vreinterpret(A)) */;
void qcp_p_vreinterpret_v_f32m4_i32m4(vint32m4_t *qcp_r, const vfloat32m4_t *qcp_a0)
/*@ With (A : list Z)
    Require UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A)
    Ensure UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_r@pre->s, 64, rv_vreinterpret(A)) */;
void qcp_p_vreinterpret_v_f32m8_i32m8(vint32m8_t *qcp_r, const vfloat32m8_t *qcp_a0)
/*@ With (A : list Z)
    Require UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, rv_vreinterpret(A)) */;
void qcp_p_vreinterpret_v_f32m8_u32m8(vuint32m8_t *qcp_r, const vfloat32m8_t *qcp_a0)
/*@ With (A : list Z)
    Require UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, rv_vreinterpret(A)) */;
void qcp_p_vreinterpret_v_i16m4_u16m4(vuint16m4_t *qcp_r, const vint16m4_t *qcp_a0)
/*@ With (A : list Z)
    Require UShortArray::undef_full(qcp_r->s, 128) * UShortArray::full(qcp_a0->s, 128, A)
    Ensure UShortArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_r@pre->s, 128, rv_vreinterpret(A)) */;
void qcp_p_vreinterpret_v_u32m1_i32m1(vint32m1_t *qcp_r, const vuint32m1_t *qcp_a0)
/*@ With (A : list Z)
    Require UIntArray::undef_full(qcp_r->s, 16) * UIntArray::full(qcp_a0->s, 16, A)
    Ensure UIntArray::full(qcp_a0@pre->s, 16, A) * UIntArray::full(qcp_r@pre->s, 16, rv_vreinterpret(A)) */;
void qcp_p_vreinterpret_v_u32m2_f32m2(vfloat32m2_t *qcp_r, const vuint32m2_t *qcp_a0)
/*@ With (A : list Z)
    Require UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, rv_vreinterpret(A)) */;
void qcp_p_vreinterpret_v_u32m8_f32m8(vfloat32m8_t *qcp_r, const vuint32m8_t *qcp_a0)
/*@ With (A : list Z)
    Require UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, rv_vreinterpret(A)) */;
void qcp_p_vreinterpret_v_u32m8_i32m8(vint32m8_t *qcp_r, const vuint32m8_t *qcp_a0)
/*@ With (A : list Z)
    Require UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A)
    Ensure UIntArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, rv_vreinterpret(A)) */;
void qcp_p_vrgather_vv_f32m2(vfloat32m2_t *qcp_r, const vfloat32m2_t *qcp_a0, const vuint32m2_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A) * UIntArray::full(qcp_a1->s, 32, B)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_a1@pre->s, 32, B) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vrgather_vv_list(32, qcp_a2@pre, A, B), T)) */;
void qcp_p_vrsub_vx_i16m8(vint16m8_t *qcp_r, const vint16m8_t *qcp_a0, short qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 256 && UShortArray::undef_full(qcp_r->s, 256) * UShortArray::full(qcp_a0->s, 256, A)
    Ensure exists T, Zlength(T) == 256 - qcp_a2@pre &&
           UShortArray::full(qcp_a0@pre->s, 256, A) * UShortArray::full(qcp_r@pre->s, 256, app(rv_vrsub16_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vsadd_vx_i16m4(vint16m4_t *qcp_r, const vint16m4_t *qcp_a0, short qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UShortArray::undef_full(qcp_r->s, 128) * UShortArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UShortArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_r@pre->s, 128, app(rv_vsadd16_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vsadd_vx_i16m8(vint16m8_t *qcp_r, const vint16m8_t *qcp_a0, short qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 256 && UShortArray::undef_full(qcp_r->s, 256) * UShortArray::full(qcp_a0->s, 256, A)
    Ensure exists T, Zlength(T) == 256 - qcp_a2@pre &&
           UShortArray::full(qcp_a0@pre->s, 256, A) * UShortArray::full(qcp_r@pre->s, 256, app(rv_vsadd16_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vsadd_vx_i8m4(vint8m4_t *qcp_r, const vint8m4_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 256 && UCharArray::undef_full(qcp_r->s, 256) * UCharArray::full(qcp_a0->s, 256, A)
    Ensure exists T, Zlength(T) == 256 - qcp_a2@pre &&
           UCharArray::full(qcp_a0@pre->s, 256, A) * UCharArray::full(qcp_r@pre->s, 256, app(rv_vsadd8_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vse16_v_u16m4(uint16_t *qcp_a0, const vuint16m4_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 &&
            UShortArray::undef_full(qcp_a0, qcp_a2) * UShortArray::full(qcp_a1->s, 128, V)
    Ensure UShortArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_u16_list(qcp_a2@pre, V)) * UShortArray::full(qcp_a1@pre->s, 128, V) */;
void qcp_p_vse32_v_f32m1(float *qcp_a0, const vfloat32m1_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 16 &&
            FloatArray::undef_full(qcp_a0, qcp_a2) * UIntArray::full(qcp_a1->s, 16, V)
    Ensure FloatArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_f32_list(qcp_a2@pre, V)) * UIntArray::full(qcp_a1@pre->s, 16, V) */;
void qcp_p_vse32_v_f32m2(float *qcp_a0, const vfloat32m2_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 &&
            FloatArray::undef_full(qcp_a0, qcp_a2) * UIntArray::full(qcp_a1->s, 32, V)
    Ensure FloatArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_f32_list(qcp_a2@pre, V)) * UIntArray::full(qcp_a1@pre->s, 32, V) */;
void qcp_p_vse32_v_f32m4(float *qcp_a0, const vfloat32m4_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 &&
            FloatArray::undef_full(qcp_a0, qcp_a2) * UIntArray::full(qcp_a1->s, 64, V)
    Ensure FloatArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_f32_list(qcp_a2@pre, V)) * UIntArray::full(qcp_a1@pre->s, 64, V) */;
void qcp_p_vse32_v_f32m8(float *qcp_a0, const vfloat32m8_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 &&
            FloatArray::undef_full(qcp_a0, qcp_a2) * UIntArray::full(qcp_a1->s, 128, V)
    Ensure FloatArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_f32_list(qcp_a2@pre, V)) * UIntArray::full(qcp_a1@pre->s, 128, V) */;
void qcp_p_vse32_v_i32m8(int32_t *qcp_a0, const vint32m8_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 &&
            IntArray::undef_full(qcp_a0, qcp_a2) * UIntArray::full(qcp_a1->s, 128, V)
    Ensure IntArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_s32_list(qcp_a2@pre, V)) * UIntArray::full(qcp_a1@pre->s, 128, V) */;
void qcp_p_vse32_v_u32m1(uint32_t *qcp_a0, const vuint32m1_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 16 &&
            UIntArray::undef_full(qcp_a0, qcp_a2) * UIntArray::full(qcp_a1->s, 16, V)
    Ensure UIntArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_u32_list(qcp_a2@pre, V)) * UIntArray::full(qcp_a1@pre->s, 16, V) */;
void qcp_p_vse32_v_u32m2(uint32_t *qcp_a0, const vuint32m2_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 &&
            UIntArray::undef_full(qcp_a0, qcp_a2) * UIntArray::full(qcp_a1->s, 32, V)
    Ensure UIntArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_u32_list(qcp_a2@pre, V)) * UIntArray::full(qcp_a1@pre->s, 32, V) */;
void qcp_p_vse32_v_u32m8(uint32_t *qcp_a0, const vuint32m8_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 &&
            UIntArray::undef_full(qcp_a0, qcp_a2) * UIntArray::full(qcp_a1->s, 128, V)
    Ensure UIntArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_u32_list(qcp_a2@pre, V)) * UIntArray::full(qcp_a1@pre->s, 128, V) */;
void qcp_p_vse8_v_i8m1(int8_t *qcp_a0, const vint8m1_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 &&
            CharArray::undef_full(qcp_a0, qcp_a2) * UCharArray::full(qcp_a1->s, 64, V)
    Ensure CharArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_s8_list(qcp_a2@pre, V)) * UCharArray::full(qcp_a1@pre->s, 64, V) */;
void qcp_p_vse8_v_i8m2(int8_t *qcp_a0, const vint8m2_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 &&
            CharArray::undef_full(qcp_a0, qcp_a2) * UCharArray::full(qcp_a1->s, 128, V)
    Ensure CharArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_s8_list(qcp_a2@pre, V)) * UCharArray::full(qcp_a1@pre->s, 128, V) */;
void qcp_p_vse8_v_i8m4(int8_t *qcp_a0, const vint8m4_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 256 &&
            CharArray::undef_full(qcp_a0, qcp_a2) * UCharArray::full(qcp_a1->s, 256, V)
    Ensure CharArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_s8_list(qcp_a2@pre, V)) * UCharArray::full(qcp_a1@pre->s, 256, V) */;
void qcp_p_vse8_v_i8mf2(int8_t *qcp_a0, const vint8mf2_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 &&
            CharArray::undef_full(qcp_a0, qcp_a2) * UCharArray::full(qcp_a1->s, 32, V)
    Ensure CharArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_s8_list(qcp_a2@pre, V)) * UCharArray::full(qcp_a1@pre->s, 32, V) */;
void qcp_p_vse8_v_u8m2(uint8_t *qcp_a0, const vuint8m2_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 &&
            UCharArray::undef_full(qcp_a0, qcp_a2) * UCharArray::full(qcp_a1->s, 128, V)
    Ensure UCharArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_u8_list(qcp_a2@pre, V)) * UCharArray::full(qcp_a1@pre->s, 128, V) */;
void qcp_p_vse8_v_u8m8(uint8_t *qcp_a0, const vuint8m8_t *qcp_a1, size_t qcp_a2)
/*@ With (V : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 512 &&
            UCharArray::undef_full(qcp_a0, qcp_a2) * UCharArray::full(qcp_a1->s, 512, V)
    Ensure UCharArray::full(qcp_a0@pre, qcp_a2@pre, rv_vse_u8_list(qcp_a2@pre, V)) * UCharArray::full(qcp_a1@pre->s, 512, V) */;
void qcp_p_vset_v_u32m2_u32m2x2(vuint32m2x2_t *qcp_r, const vuint32m2x2_t *qcp_a0, size_t qcp_a1, const vuint32m2_t *qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a1 && qcp_a1 < 2 && UIntArray::undef_full(qcp_r->s, 64) *
      UIntArray::full(qcp_a0->s, 64, A) * UIntArray::full(qcp_a2->s, 32, B)
    Ensure UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_a2@pre->s, 32, B) *
      UIntArray::full(qcp_r@pre->s, 64, rv_vset_list(32, qcp_a1@pre, A, B)) */;
void qcp_p_vsext_vf4_i32m4(vint32m4_t *qcp_r, const vint8m1_t *qcp_a0, size_t qcp_a1)
/*@ With (A : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UCharArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a1@pre &&
           UCharArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vsext_vf4_list(qcp_a1@pre, A), T)) */;
void qcp_p_vsext_vf4_i32m8(vint32m8_t *qcp_r, const vint8m2_t *qcp_a0, size_t qcp_a1)
/*@ With (A : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UCharArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vsext_vf4_list(qcp_a1@pre, A), T)) */;
void qcp_p_vsll_vx_i16m8(vint16m8_t *qcp_r, const vint16m8_t *qcp_a0, size_t qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 256 && UShortArray::undef_full(qcp_r->s, 256) * UShortArray::full(qcp_a0->s, 256, A)
    Ensure exists T, Zlength(T) == 256 - qcp_a2@pre &&
           UShortArray::full(qcp_a0@pre->s, 256, A) * UShortArray::full(qcp_r@pre->s, 256, app(rv_vsll16_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vsll_vx_i8m1(vint8m1_t *qcp_r, const vint8m1_t *qcp_a0, size_t qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UCharArray::undef_full(qcp_r->s, 64) * UCharArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UCharArray::full(qcp_a0@pre->s, 64, A) * UCharArray::full(qcp_r@pre->s, 64, app(rv_vsll_vx_i8_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vsll_vx_u32m2(vuint32m2_t *qcp_r, const vuint32m2_t *qcp_a0, size_t qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_r->s, 32) * UIntArray::full(qcp_a0->s, 32, A)
    Ensure exists T, Zlength(T) == 32 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 32, A) * UIntArray::full(qcp_r@pre->s, 32, app(rv_vsll_vx_u32_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vsmul_vv_i16m8(vint16m8_t *qcp_r, const vint16m8_t *qcp_a0, const vint16m8_t *qcp_a1, size_t qcp_a2, size_t qcp_a3)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 3 && 0 <= qcp_a3 && qcp_a3 <= 256 && UShortArray::undef_full(qcp_r->s, 256) * UShortArray::full(qcp_a0->s, 256, A) * UShortArray::full(qcp_a1->s, 256, B)
    Ensure exists T, Zlength(T) == 256 - qcp_a3@pre &&
           UShortArray::full(qcp_a0@pre->s, 256, A) * UShortArray::full(qcp_a1@pre->s, 256, B) * UShortArray::full(qcp_r@pre->s, 256, app(rv_vsmul16_vv_list(qcp_a3@pre, A, B, qcp_a2@pre), T)) */;
void qcp_p_vsmul_vx_i16m8(vint16m8_t *qcp_r, const vint16m8_t *qcp_a0, short qcp_a1, size_t qcp_a2, size_t qcp_a3)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 3 && 0 <= qcp_a3 && qcp_a3 <= 256 && UShortArray::undef_full(qcp_r->s, 256) * UShortArray::full(qcp_a0->s, 256, A)
    Ensure exists T, Zlength(T) == 256 - qcp_a3@pre &&
           UShortArray::full(qcp_a0@pre->s, 256, A) * UShortArray::full(qcp_r@pre->s, 256, app(rv_vsmul16_vx_list(qcp_a3@pre, A, qcp_a1@pre, qcp_a2@pre), T)) */;
void qcp_p_vsra_vx_i32m4(vint32m4_t *qcp_r, const vint32m4_t *qcp_a0, size_t qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vsra_vx_i32_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vsseg2e32_v_u32m2x2(uint32_t *qcp_a0, const vuint32m2x2_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 32 && UIntArray::undef_full(qcp_a0, 2 * qcp_a2) * UIntArray::full(qcp_a1->s, 64, A)
    Ensure UIntArray::full(qcp_a1@pre->s, 64, A) *
      UIntArray::full(qcp_a0@pre, 2 * qcp_a2@pre, rv_vsseg_list(2, 32, qcp_a2@pre, A)) */;
void qcp_p_vsub_vx_i32m4(vint32m4_t *qcp_r, const vint32m4_t *qcp_a0, int qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vsub_vx_i32_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vundefined_u32m2x2(vuint32m2x2_t *qcp_r)
/*@ Require UIntArray::undef_full(qcp_r->s, 64)
    Ensure exists T, Zlength(T) == 64 && UIntArray::full(qcp_r@pre->s, 64, rv_vundefined(T)) */;
void qcp_p_vwadd_wv_i16m4(vint16m4_t *qcp_r, const vint16m4_t *qcp_a0, const vint8m2_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UShortArray::undef_full(qcp_r->s, 128) * UShortArray::full(qcp_a0->s, 128, A) * UCharArray::full(qcp_a1->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UShortArray::full(qcp_a0@pre->s, 128, A) * UCharArray::full(qcp_a1@pre->s, 128, B) * UShortArray::full(qcp_r@pre->s, 128, app(rv_vwadd_wv_i16_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vwadd_wv_i32m4(vint32m4_t *qcp_r, const vint32m4_t *qcp_a0, const vint16m2_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UIntArray::undef_full(qcp_r->s, 64) * UIntArray::full(qcp_a0->s, 64, A) * UShortArray::full(qcp_a1->s, 64, B)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 64, A) * UShortArray::full(qcp_a1@pre->s, 64, B) * UIntArray::full(qcp_r@pre->s, 64, app(rv_vwadd_wv_i32_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vwadd_wv_i32m8(vint32m8_t *qcp_r, const vint32m8_t *qcp_a0, const vint16m4_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A) * UShortArray::full(qcp_a1->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_a1@pre->s, 128, B) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vwadd_wv_i32_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vwaddu_vv_u16m4(vuint16m4_t *qcp_r, const vuint8m2_t *qcp_a0, const vuint8m2_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UShortArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a0->s, 128, A) * UCharArray::full(qcp_a1->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UCharArray::full(qcp_a0@pre->s, 128, A) * UCharArray::full(qcp_a1@pre->s, 128, B) * UShortArray::full(qcp_r@pre->s, 128, app(rv_vwaddu8_16_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vwaddu_wv_u32m8(vuint32m8_t *qcp_r, const vuint32m8_t *qcp_a0, const vuint16m4_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UIntArray::full(qcp_a0->s, 128, A) * UShortArray::full(qcp_a1->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UIntArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_a1@pre->s, 128, B) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vwaddu32_16_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vwmul_vv_i32m8(vint32m8_t *qcp_r, const vint16m4_t *qcp_a0, const vint16m4_t *qcp_a1, size_t qcp_a2)
/*@ With (A : list Z) (B : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UShortArray::full(qcp_a0->s, 128, A) * UShortArray::full(qcp_a1->s, 128, B)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UShortArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_a1@pre->s, 128, B) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vwmul16_32_list(qcp_a2@pre, A, B), T)) */;
void qcp_p_vwmul_vx_i16m2(vint16m2_t *qcp_r, const vint8m1_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 64 && UShortArray::undef_full(qcp_r->s, 64) * UCharArray::full(qcp_a0->s, 64, A)
    Ensure exists T, Zlength(T) == 64 - qcp_a2@pre &&
           UCharArray::full(qcp_a0@pre->s, 64, A) * UShortArray::full(qcp_r@pre->s, 64, app(rv_vwmul_vx_i8_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vwsub_vx_i16m4(vint16m4_t *qcp_r, const vint8m2_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 128 && UShortArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a2@pre &&
           UCharArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_r@pre->s, 128, app(rv_vwsub8_16_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vwsub_vx_i16m8(vint16m8_t *qcp_r, const vint8m4_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)
/*@ With (A : list Z)
    Require 0 <= qcp_a2 && qcp_a2 <= 256 && UShortArray::undef_full(qcp_r->s, 256) * UCharArray::full(qcp_a0->s, 256, A)
    Ensure exists T, Zlength(T) == 256 - qcp_a2@pre &&
           UCharArray::full(qcp_a0@pre->s, 256, A) * UShortArray::full(qcp_r@pre->s, 256, app(rv_vwsub8_16_list(qcp_a2@pre, A, qcp_a1@pre), T)) */;
void qcp_p_vzext_vf2_u16m4(vuint16m4_t *qcp_r, const vuint8m2_t *qcp_a0, size_t qcp_a1)
/*@ With (A : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 128 && UShortArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UCharArray::full(qcp_a0@pre->s, 128, A) * UShortArray::full(qcp_r@pre->s, 128, app(rv_vzext8_list(qcp_a1@pre, A), T)) */;
void qcp_p_vzext_vf2_u32m8(vuint32m8_t *qcp_r, const vuint16m4_t *qcp_a0, size_t qcp_a1)
/*@ With (A : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UShortArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UShortArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vzext16_list(qcp_a1@pre, A), T)) */;
void qcp_p_vzext_vf4_u32m8(vuint32m8_t *qcp_r, const vuint8m2_t *qcp_a0, size_t qcp_a1)
/*@ With (A : list Z)
    Require 0 <= qcp_a1 && qcp_a1 <= 128 && UIntArray::undef_full(qcp_r->s, 128) * UCharArray::full(qcp_a0->s, 128, A)
    Ensure exists T, Zlength(T) == 128 - qcp_a1@pre &&
           UCharArray::full(qcp_a0@pre->s, 128, A) * UIntArray::full(qcp_r@pre->s, 128, app(rv_vzext8_list(qcp_a1@pre, A), T)) */;
void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;
typedef unsigned long long uintptr_t;
/*@ Import Coq Require Import C17Packw.RvvProgress */
/*@ Extern Coq (PWMap :: *) (PWOutput :: *) (PWCall :: *) */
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
 Ensure pw_data(F) * pw_output(W,pw_program(F,G,O)) */;
void test_rvv(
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
                     (vf1:Z -> Z) (vf2:Z -> Z)
 Require g>0 && nc>0 && kc>0 && weights>0 && packed_weights>0 &&
   g == pw_groups(G) && nc == pw_channels(G) && kc == pw_depth(G) &&
   nr == 2 && kr == 1 && sr == 1 && extra_bytes == pw_extra_bytes(G) &&
   weights == pw_weights(G) && bias == pw_bias(G) && packed_weights == pw_output_base(G) &&
   pw_program_storage(F,W,G) && pw_map_nodup(F) && vsl_ok(16,vf1) && vsl_ok(32,vf2) &&
   pw_data(F) * pw_output(W,O)
 Ensure pw_data(F) * pw_output(W,pw_program(F,G,O)) */;
/*@ Import Coq Require Import X32Packw.ObservationFacts */
/*@ Extern Coq (pw_exact:PWOutput->Z->Z->Prop)
 (pw_observation:PWMap->PWCall->PWOutput->Z->Z->Prop)
 (In:{A}->A->list A->Prop) */
/*@ include strategies "observe.strategies" */
uint32_t pw_read_output(const uint32_t* p)
/*@ With (W:list Z) (O:PWOutput) (x:Z)
 Require p>0 && NoDup(W) && In(p,W) && pw_exact(O,p,x) && pw_output(W,O)
 Ensure __return==x && pw_output(W,O) */
{
 return *p;
}

int test_equivalence(size_t g,size_t nc,size_t kc,size_t nr,size_t kr,size_t sr,
 const uint32_t*weights,const uint32_t*bias,const void*scale,
 uint32_t*packed_weights,size_t extra_bytes,const void*params,const uint32_t*address)
/*@ With (F:PWMap) (W:list Z) (G:PWCall) (O:PWOutput) (x:Z)
 (vf1:Z -> Z) (vf2:Z -> Z)
 Require g>0 && nc>0 && kc>0 && weights>0 && packed_weights>0 &&
 g==pw_groups(G) && nc==pw_channels(G) && kc==pw_depth(G) &&
 extra_bytes==pw_extra_bytes(G) && nr==2 && kr==1 && sr==1 &&
 pw_program_storage(F,W,G) && pw_map_nodup(F) &&
 weights==pw_weights(G) && bias==pw_bias(G) && packed_weights==pw_output_base(G) &&
 vsl_ok(16,vf1) && vsl_ok(32,vf2) &&
 address>0 && In(address,W) && pw_observation(F,G,O,address,x) &&
 pw_data(F) * pw_output(W,O)
 Ensure __return==1 && pw_data(F) * pw_output(W,pw_program(F,G,O)) */
{
 test_neon(g,nc,kc,nr,kr,sr,weights,bias,scale,packed_weights,extra_bytes,params) /*@ where F=F,W=W,G=G */;
 const uint32_t left=pw_read_output(address) /*@ where W=W,x=x */;
 test_rvv(g,nc,kc,nr,kr,sr,weights,bias,scale,packed_weights,extra_bytes,params) /*@ where F=F,W=W,G=G,vf1=vf1,vf2=vf2 */;
 const uint32_t right=pw_read_output(address) /*@ where W=W,x=x */;
 return left==right;
}
