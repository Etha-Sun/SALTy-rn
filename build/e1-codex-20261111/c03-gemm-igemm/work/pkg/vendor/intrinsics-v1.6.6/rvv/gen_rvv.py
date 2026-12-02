#!/usr/bin/env python3
"""Generator of the unified RVV intrinsic contract library (types + contracts, one header per VLEN) and of the
machine-readable operation table rvv_ops.json used by the differential-test generator and by check.py.

usage: gen_rvv.py <outdir>      writes rvv_contracts_vlen{128,256,512}.h and rvv_ops.json

Conventions (supervisor rulings 1,2,10-15): register cells = unsigned same-width lane (u8/u16/u32), float = bit patterns, masks =
unsigned char lanes 0/1; loads: general base+index form; stores: exact-vl undef form; vsetvl: deterministic, parameterised by a
universally quantified function vf (W14 form); tail-agnostic results = `exists T, Zlength(T) == N - vl && ... app(f(vl,...), T)`.
"""
import json, os, re, sys

VLENS = (128, 256, 512)

# ------------------------------------------------------------------------------------------------ types
def reg_info(ctype, vlen):
    """(cell C type, QCP predicate prefix, lanes) of a register struct type"""
    m = re.match(r'^v(int|uint|float)(8|16|32|64)(m1|m2|m4|m8|mf2)_t$', ctype)
    if m:
        sew = int(m.group(2))
        lm = {'m1': (1, 1), 'm2': (2, 1), 'm4': (4, 1), 'm8': (8, 1), 'mf2': (1, 2)}[m.group(3)]
        lanes = vlen * lm[0] // (sew * lm[1])
        cell, pred = {8: ('unsigned char', 'UCharArray'), 16: ('unsigned short', 'UShortArray'),
                      32: ('unsigned int', 'UIntArray')}[sew]
        return cell, pred, lanes
    m = re.match(r'^v(?:float|uint)32m([12])x(\d+)_t$', ctype)       # segment tuple: nf components of one m1 register, flat component-major cell array
    if m:
        return 'unsigned int', 'UIntArray', int(m.group(1)) * int(m.group(2)) * vlen // 32
    m = re.match(r'^vbool(\d+)_t$', ctype)
    if m:
        return 'unsigned char', 'UCharArray', vlen // int(m.group(1))
    raise ValueError(ctype)


MEM = {  # C pointer element type -> (predicate, element bytes, coq element type)
    'signed char': ('CharArray', 1, 'Z'), 'int8_t': ('CharArray', 1, 'Z'),
    'unsigned char': ('UCharArray', 1, 'Z'), 'uint8_t': ('UCharArray', 1, 'Z'),
    'float': ('FloatArray', 4, 'fp32'), 'uint16_t': ('UShortArray', 2, 'Z'),
    'int32_t': ('IntArray', 4, 'Z'), 'int': ('IntArray', 4, 'Z'), 'uint32_t': ('UIntArray', 4, 'Z'),
}

# ------------------------------------------------------------------------------------------------ operation table
# name -> dict(shape=..., fn=..., order=[...], conv=...)
# order tokens: 'vl' | argument names qcp_aK / qcp_a ; scalars converted by 'conv': 'bits' (float->bits32) / None
def M(fn, order, **kw):
    return dict(shape='map', fn=fn, order=order, **kw)


OPS = {
    # arithmetic, float
    'qcp_p_vfadd_vv_f32m2': M('rv_vfadd_vv_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfadd_vv_f32m4': M('rv_vfadd_vv_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfadd_vf_f32m2': M('rv_vfadd_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfadd_vf_f32m4': M('rv_vfadd_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfsub_vv_f32m4': M('rv_vfsub_vv_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfsub_vf_f32m2': M('rv_vfsub_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfrsub_vf_f32m2': M('rv_vfrsub_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmul_vv_f32m2': M('rv_vfmul_vv_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmul_vv_f32m4': M('rv_vfmul_vv_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmul_vf_f32m2': M('rv_vfmul_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmul_vf_f32m4': M('rv_vfmul_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfdiv_vv_f32m2': M('rv_vfdiv_vv_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmax_vf_f32m2': M('rv_vfmax_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmax_vf_f32m4': M('rv_vfmax_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmin_vf_f32m2': M('rv_vfmin_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmin_vf_f32m4': M('rv_vfmin_vf_list', ['a2', 'a0', 'a1']),
    # fused multiply-add (vd = a0, scalar a1 or vs1 = a1, vs2 = a2; vl = a3)
    'qcp_p_vfmacc_vf_f32m2': M('rv_vfmacc_vf_list', ['a3', 'a0', 'a2', 'a1']),
    'qcp_p_vfmacc_vv_f32m2': M('rv_vfmacc_vv_list', ['a3', 'a0', 'a1', 'a2']),
    'qcp_p_vfmadd_vf_f32m2': M('rv_vfmadd_vf_list', ['a3', 'a0', 'a2', 'a1']),
    'qcp_p_vfmadd_vv_f32m2': M('rv_vfmadd_vv_list', ['a3', 'a0', 'a1', 'a2']),
    'qcp_p_vfmsub_vf_f32m2': M('rv_vfmsub_vf_list', ['a3', 'a0', 'a2', 'a1']),
    # conversions
    'qcp_p_vfcvt_x_f_v_i32m2': M('rv_vfcvt_x_f_list', ['a1', 'a0']),
    'qcp_p_vfcvt_f_x_v_f32m4': M('rv_vfcvt_f_x_list', ['a1', 'a0']),
    # compare / merge
    'qcp_p_vmflt_vf_f32m2_b16': M('rv_vmflt_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vmslt_vx_i32m2_b16': M('rv_vmslt_vx_list', ['a2', 'a0', 'a1']),
    'qcp_p_vmslt_vx_i32m4_b8': M('rv_vmslt_vx_list', ['a2', 'a0', 'a1']),
    'qcp_p_vmerge_vvm_f32m2': M('rv_vmerge_vvm_list', ['a3', 'a0', 'a1', 'a2']),
    'qcp_p_vmerge_vvm_i32m4': M('rv_vmerge_vvm_list', ['a3', 'a0', 'a1', 'a2']),
    'qcp_p_vfmerge_vfm_f32m2': M('rv_vfmerge_vfm_list', ['a3', 'a0', 'a1', 'a2']),
    'qcp_p_vfmerge_vfm_f32m4': M('rv_vfmerge_vfm_list', ['a3', 'a0', 'a1', 'a2']),
    # moves / permutes
    'qcp_p_vfmv_v_f_f32m2': M('rv_vfmv_v_f_list', ['a1', 'a0']),
    'qcp_p_vfmv_v_f_f32m4': M('rv_vfmv_v_f_list', ['a1', 'a0']),
    'qcp_p_vfslide1up_vf_f32m2': M('rv_vfslide1up_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vrgather_vv_f32m2': M('rv_vrgather_vv_list', ['N', 'a2', 'a0', 'a1']),
    # integer
    'qcp_p_vadd_vv_u32m2': M('rv_vadd_vv_u32_list', ['a2', 'a0', 'a1']),
    'qcp_p_vadd_vx_i32m2': M('rv_vadd_vx_i32_list', ['a2', 'a0', 'a1']),
    'qcp_p_vsub_vx_i32m4': M('rv_vsub_vx_i32_list', ['a2', 'a0', 'a1']),
    'qcp_p_vmul_vv_i32m4': M('rv_vmul_vv_i32_list', ['a2', 'a0', 'a1']),
    'qcp_p_vsll_vx_u32m2': M('rv_vsll_vx_u32_list', ['a2', 'a0', 'a1']),
    'qcp_p_vand_vx_u32m2': M('rv_vand_vx_u32_list', ['a2', 'a0', 'a1']),
    'qcp_p_vor_vx_u32m2': M('rv_vor_vx_u32_list', ['a2', 'a0', 'a1']),
    'qcp_p_vsext_vf4_i32m4': M('rv_vsext_vf4_list', ['a1', 'a0']),
    'qcp_p_vncvt_x_x_w_i16m1': M('rv_vncvt_32_16_list', ['a1', 'a0']),
    'qcp_p_vncvt_x_x_w_i8mf2': M('rv_vncvt_16_8_list', ['a1', 'a0']),
    # narrowing clip: shift amount a1 must be 0 (the only form used), vxrm a2 in 0..3 (irrelevant for shift 0), vl a3
    'qcp_p_vnclip_wx_i16m2': M('rv_vnclip_32_16_list', ['a3', 'a0'], req='qcp_a1 == 0 && 0 <= qcp_a2 && qcp_a2 <= 3'),
    'qcp_p_vnclip_wx_i8m1': M('rv_vnclip_16_8_list', ['a3', 'a0'], req='qcp_a1 == 0 && 0 <= qcp_a2 && qcp_a2 <= 3'),
    # tail undisturbed, in-place accumulate (a0 == a1 is the maskedoff/vs2 operand; a2 the other operand)
    'qcp_p_vmax_vv_i8m8_tu': dict(shape='tu', fn='rv_vmax_s8_tu_list'),
    'qcp_p_vmin_vv_i8m8_tu': dict(shape='tu', fn='rv_vmin_s8_tu_list'),
    'qcp_p_vmaxu_vv_u8m8_tu': dict(shape='tu', fn='rv_vmax_u8_tu_list'),
    'qcp_p_vminu_vv_u8m8_tu': dict(shape='tu', fn='rv_vmin_u8_tu_list'),
    'qcp_p_vfmax_vv_f32m8_tu': dict(shape='tu', fn='rv_vfmax_vv_tu_list'),
    # reductions
    'qcp_p_vredmax': dict(shape='red', fn='rv_vredmax_s8_val'),
    'qcp_p_vredmin': dict(shape='red', fn='rv_vredmin_s8_val'),
    'qcp_p_vredmaxu': dict(shape='red', fn='rv_vredmax_u8_val'),
    'qcp_p_vredminu': dict(shape='red', fn='rv_vredmin_u8_val'),
    'qcp_p_vfredmax_vs_f32m8_f32m1': dict(shape='fred', fn='rv_vfredmax_val'),
    # scalar reads
    'qcp_p_vmv_x_s_i8m1_i8': dict(shape='xs', fn='rv_vmv_x_s_s8'),
    'qcp_p_vmv_x_s_u8m1_u8': dict(shape='xs', fn='rv_vmv_x_s_u8'),
    'qcp_p_vfmv_f_s_f32m1_f32': dict(shape='fs'),
    # memory
    'qcp_p_vle8_v_i8m1': dict(shape='load', fn='rv_vle_s8_list'),
    'qcp_p_vle8_v_i8m8': dict(shape='load', fn='rv_vle_s8_list'),
    'qcp_p_vle8_v_u8m1': dict(shape='load', fn='rv_vle_u8_list'),
    'qcp_p_vle8_v_u8m8': dict(shape='load', fn='rv_vle_u8_list'),
    'qcp_p_vle32_v_f32m1': dict(shape='load', fn='rv_vle_f32_list'),
    'qcp_p_vle32_v_f32m2': dict(shape='load', fn='rv_vle_f32_list'),
    'qcp_p_vle32_v_f32m4': dict(shape='load', fn='rv_vle_f32_list'),
    'qcp_p_vle32_v_f32m8': dict(shape='load', fn='rv_vle_f32_list'),
    'qcp_p_vluxei8_v_u8m8': dict(shape='gather', fn='rv_vluxei8_list'),
    'qcp_p_vse8_v_i8m1': dict(shape='store', fn='rv_vse_s8_list'),
    'qcp_p_vse8_v_i8mf2': dict(shape='store', fn='rv_vse_s8_list'),
    'qcp_p_vse8_v_u8m8': dict(shape='store', fn='rv_vse_u8_list'),
    'qcp_p_vse32_v_f32m2': dict(shape='store', fn='rv_vse_f32_list'),
    'qcp_p_vse32_v_f32m4': dict(shape='store', fn='rv_vse_f32_list'),
}
for n in ('qcp_p_vreinterpret_v_f32m2_i32m2', 'qcp_p_vreinterpret_v_f32m2_u32m2', 'qcp_p_vreinterpret_v_u32m2_f32m2',
          'qcp_p_vreinterpret_v_f32m4_i32m4'):
    OPS[n] = dict(shape='whole', fn='rv_vreinterpret')
for n in ('vfloat32m2', 'vfloat32m4', 'vfloat32m8', 'vint32m2', 'vint32m4', 'vint8m8', 'vuint8m8'):
    OPS['qcp_p_copy_%s_t' % n] = dict(shape='copy')
for n, (e, m) in {'__riscv_vsetvl_e32m2': (32, 2), '__riscv_vsetvl_e32m4': (32, 4), '__riscv_vsetvl_e32m8': (32, 8),
                  '__riscv_vsetvl_e8m1': (8, 1), '__riscv_vsetvl_e8m8': (8, 8)}.items():
    OPS[n] = dict(shape='vsetvl', sew=e, lmul=m)


# v1.1 additions: signatures as emitted by rvv_ptr_lower 1.15.0 (qcp_rvv_ptr_ops.proto.h of the E1 kernels c01-qd8-qc4w-gemm Bopt-rvv and
# c02-dwconv-minmax Bopt-rvv), `unsigned long` spelled size_t like in every other library contract
EXTRA_SIGS = {
    'qcp_p_vle32_v_i32m4': 'void qcp_p_vle32_v_i32m4(vint32m4_t *qcp_r, const int32_t *qcp_a0, size_t qcp_a1)',
    'qcp_p_vmul_vx_i32m4': 'void qcp_p_vmul_vx_i32m4(vint32m4_t *qcp_r, const vint32m4_t *qcp_a0, int qcp_a1, size_t qcp_a2)',
    'qcp_p_vsll_vx_i8m1': 'void qcp_p_vsll_vx_i8m1(vint8m1_t *qcp_r, const vint8m1_t *qcp_a0, size_t qcp_a1, size_t qcp_a2)',
    'qcp_p_vand_vx_i8m1': 'void qcp_p_vand_vx_i8m1(vint8m1_t *qcp_r, const vint8m1_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)',
    'qcp_p_vwmul_vx_i16m2': 'void qcp_p_vwmul_vx_i16m2(vint16m2_t *qcp_r, const vint8m1_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)',
    'qcp_p_vwadd_wv_i32m4': 'void qcp_p_vwadd_wv_i32m4(vint32m4_t *qcp_r, const vint32m4_t *qcp_a0, const vint16m2_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vsra_vx_i32m4': 'void qcp_p_vsra_vx_i32m4(vint32m4_t *qcp_r, const vint32m4_t *qcp_a0, size_t qcp_a1, size_t qcp_a2)',
    'qcp_p_vfmacc_vv_f32m4': 'void qcp_p_vfmacc_vv_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, const vfloat32m4_t *qcp_a2, size_t qcp_a3)',
    'qcp_p_copy_vint8m1_t': 'void qcp_p_copy_vint8m1_t(vint8m1_t *qcp_r, const vint8m1_t *qcp_a)',
    'qcp_p_copy_vint16m2_t': 'void qcp_p_copy_vint16m2_t(vint16m2_t *qcp_r, const vint16m2_t *qcp_a)',
}
OPS.update({
    'qcp_p_vle32_v_i32m4': dict(shape='load', fn='rv_vle_s32_list'),
    'qcp_p_vmul_vx_i32m4': M('rv_vmul_vx_i32_list', ['a2', 'a0', 'a1']),
    'qcp_p_vsll_vx_i8m1': M('rv_vsll_vx_i8_list', ['a2', 'a0', 'a1']),
    'qcp_p_vand_vx_i8m1': M('rv_vand_vx_i8_list', ['a2', 'a0', 'a1']),
    'qcp_p_vwmul_vx_i16m2': M('rv_vwmul_vx_i8_list', ['a2', 'a0', 'a1']),
    'qcp_p_vwadd_wv_i32m4': M('rv_vwadd_wv_i32_list', ['a2', 'a0', 'a1']),
    'qcp_p_vsra_vx_i32m4': M('rv_vsra_vx_i32_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmacc_vv_f32m4': M('rv_vfmacc_vv_list', ['a3', 'a0', 'a1', 'a2']),
    'qcp_p_copy_vint8m1_t': dict(shape='copy'),
    'qcp_p_copy_vint16m2_t': dict(shape='copy'),
})


# v1.1 batch 2 (E1 requests c03/c04/c05/c07; signatures from rvv_ptr_lower 1.15.0 on the E1 Bopt-rvv kernels)
EXTRA_SIGS.update({
    'qcp_p_vfmacc_vf_f32m4': 'void qcp_p_vfmacc_vf_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, float qcp_a1, const vfloat32m4_t *qcp_a2, size_t qcp_a3)',
    'qcp_p_vfmadd_vf_f32m4': 'void qcp_p_vfmadd_vf_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, float qcp_a1, const vfloat32m4_t *qcp_a2, size_t qcp_a3)',
    'qcp_p_vfmax_vv_f32m4': 'void qcp_p_vfmax_vv_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vfmin_vv_f32m4': 'void qcp_p_vfmin_vv_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vfmax_vv_f32m8': 'void qcp_p_vfmax_vv_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, const vfloat32m8_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vfmax_vf_f32m8': 'void qcp_p_vfmax_vf_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, float qcp_a1, size_t qcp_a2)',
    'qcp_p_vfmin_vf_f32m8': 'void qcp_p_vfmin_vf_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, float qcp_a1, size_t qcp_a2)',
    'qcp_p_vse32_v_f32m8': 'void qcp_p_vse32_v_f32m8(float *qcp_a0, const vfloat32m8_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vse32_v_u32m8': 'void qcp_p_vse32_v_u32m8(uint32_t *qcp_a0, const vuint32m8_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vmv_v_x_u32m8': 'void qcp_p_vmv_v_x_u32m8(vuint32m8_t *qcp_r, unsigned int qcp_a0, size_t qcp_a1)',
    'qcp_p_vmfgt_vv_f32m8_b4': 'void qcp_p_vmfgt_vv_f32m8_b4(vbool4_t *qcp_r, const vfloat32m8_t *qcp_a0, const vfloat32m8_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vmerge_vxm_u32m8': 'void qcp_p_vmerge_vxm_u32m8(vuint32m8_t *qcp_r, const vuint32m8_t *qcp_a0, unsigned int qcp_a1, const vbool4_t *qcp_a2, size_t qcp_a3)',
    'qcp_p_copy_vuint32m8_t': 'void qcp_p_copy_vuint32m8_t(vuint32m8_t *qcp_r, const vuint32m8_t *qcp_a)',
    'qcp_p_copy_vfloat32m1_t': 'void qcp_p_copy_vfloat32m1_t(vfloat32m1_t *qcp_r, const vfloat32m1_t *qcp_a)',
    'qcp_p_copy_vint32m1_t': 'void qcp_p_copy_vint32m1_t(vint32m1_t *qcp_r, const vint32m1_t *qcp_a)',
    'qcp_p_vadd_vx_i32m1': 'void qcp_p_vadd_vx_i32m1(vint32m1_t *qcp_r, const vint32m1_t *qcp_a0, int qcp_a1, size_t qcp_a2)',
    'qcp_p_vfmacc_vf_f32m1': 'void qcp_p_vfmacc_vf_f32m1(vfloat32m1_t *qcp_r, const vfloat32m1_t *qcp_a0, float qcp_a1, const vfloat32m1_t *qcp_a2, size_t qcp_a3)',
    'qcp_p_vfmax_vf_f32m1': 'void qcp_p_vfmax_vf_f32m1(vfloat32m1_t *qcp_r, const vfloat32m1_t *qcp_a0, float qcp_a1, size_t qcp_a2)',
    'qcp_p_vfmin_vf_f32m1': 'void qcp_p_vfmin_vf_f32m1(vfloat32m1_t *qcp_r, const vfloat32m1_t *qcp_a0, float qcp_a1, size_t qcp_a2)',
    'qcp_p_vfmv_v_f_f32m1': 'void qcp_p_vfmv_v_f_f32m1(vfloat32m1_t *qcp_r, float qcp_a0, size_t qcp_a1)',
    'qcp_p_vfslide1down_vf_f32m1': 'void qcp_p_vfslide1down_vf_f32m1(vfloat32m1_t *qcp_r, const vfloat32m1_t *qcp_a0, float qcp_a1, size_t qcp_a2)',
    'qcp_p_vfslide1down_vf_f32m4': 'void qcp_p_vfslide1down_vf_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, float qcp_a1, size_t qcp_a2)',
    'qcp_p_vfslide1up_vf_f32m4': 'void qcp_p_vfslide1up_vf_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, float qcp_a1, size_t qcp_a2)',
    'qcp_p_vget_v_f32m1x6_f32m1': 'void qcp_p_vget_v_f32m1x6_f32m1(vfloat32m1_t *qcp_r, const vfloat32m1x6_t *qcp_a0, size_t qcp_a1)',
    'qcp_p_vid_v_u32m1': 'void qcp_p_vid_v_u32m1(vuint32m1_t *qcp_r, size_t qcp_a0)',
    'qcp_p_vlseg6e32_v_f32m1x6': 'void qcp_p_vlseg6e32_v_f32m1x6(vfloat32m1x6_t *qcp_r, const float *qcp_a0, size_t qcp_a1)',
    'qcp_p_vmand_mm_b32': 'void qcp_p_vmand_mm_b32(vbool32_t *qcp_r, const vbool32_t *qcp_a0, const vbool32_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vmerge_vvm_f32m1': 'void qcp_p_vmerge_vvm_f32m1(vfloat32m1_t *qcp_r, const vfloat32m1_t *qcp_a0, const vfloat32m1_t *qcp_a1, const vbool32_t *qcp_a2, size_t qcp_a3)',
    'qcp_p_vmsge_vx_i32m1_b32': 'void qcp_p_vmsge_vx_i32m1_b32(vbool32_t *qcp_r, const vint32m1_t *qcp_a0, int qcp_a1, size_t qcp_a2)',
    'qcp_p_vmslt_vx_i32m1_b32': 'void qcp_p_vmslt_vx_i32m1_b32(vbool32_t *qcp_r, const vint32m1_t *qcp_a0, int qcp_a1, size_t qcp_a2)',
    'qcp_p_vmul_vx_u32m1': 'void qcp_p_vmul_vx_u32m1(vuint32m1_t *qcp_r, const vuint32m1_t *qcp_a0, unsigned int qcp_a1, size_t qcp_a2)',
    'qcp_p_vreinterpret_v_u32m1_i32m1': 'void qcp_p_vreinterpret_v_u32m1_i32m1(vint32m1_t *qcp_r, const vuint32m1_t *qcp_a0)',
    'qcp_p_vse32_v_f32m1': 'void qcp_p_vse32_v_f32m1(float *qcp_a0, const vfloat32m1_t *qcp_a1, size_t qcp_a2)',
    '__riscv_vsetvlmax_e32m1': 'size_t __riscv_vsetvlmax_e32m1(void)',
    '__riscv_vsetvlmax_e32m4': 'size_t __riscv_vsetvlmax_e32m4(void)',
    '__riscv_vsetvl_e32m1': 'size_t __riscv_vsetvl_e32m1(size_t avl)',
})
OPS.update({
    'qcp_p_vfmacc_vf_f32m4': M('rv_vfmacc_vf_list', ['a3', 'a0', 'a2', 'a1']),
    'qcp_p_vfmadd_vf_f32m4': M('rv_vfmadd_vf_list', ['a3', 'a0', 'a2', 'a1']),
    'qcp_p_vfmax_vv_f32m4': M('rv_vfmax_vv_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmin_vv_f32m4': M('rv_vfmin_vv_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmax_vv_f32m8': M('rv_vfmax_vv_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmax_vf_f32m8': M('rv_vfmax_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmin_vf_f32m8': M('rv_vfmin_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vse32_v_f32m8': dict(shape='store', fn='rv_vse_f32_list'),
    'qcp_p_vse32_v_u32m8': dict(shape='store', fn='rv_vse_u32_list'),
    'qcp_p_vmv_v_x_u32m8': M('rv_vmv_v_x_u32_list', ['a1', 'a0']),
    'qcp_p_vmfgt_vv_f32m8_b4': M('rv_vmfgt_vv_list', ['a2', 'a0', 'a1']),
    'qcp_p_vmerge_vxm_u32m8': M('rv_vmerge_vxm_list', ['a3', 'a0', 'a1', 'a2']),
    'qcp_p_copy_vuint32m8_t': dict(shape='copy'),
    'qcp_p_copy_vfloat32m1_t': dict(shape='copy'),
    'qcp_p_copy_vint32m1_t': dict(shape='copy'),
    'qcp_p_vadd_vx_i32m1': M('rv_vadd_vx_i32_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmacc_vf_f32m1': M('rv_vfmacc_vf_list', ['a3', 'a0', 'a2', 'a1']),
    'qcp_p_vfmax_vf_f32m1': M('rv_vfmax_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmin_vf_f32m1': M('rv_vfmin_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfmv_v_f_f32m1': M('rv_vfmv_v_f_list', ['a1', 'a0']),
    'qcp_p_vfslide1down_vf_f32m1': M('rv_vfslide1down_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfslide1down_vf_f32m4': M('rv_vfslide1down_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vfslide1up_vf_f32m4': M('rv_vfslide1up_vf_list', ['a2', 'a0', 'a1']),
    'qcp_p_vget_v_f32m1x6_f32m1': dict(shape='vget', fn='rv_vget_list'),
    'qcp_p_vid_v_u32m1': M('rv_vid_list', ['a0']),
    'qcp_p_vlseg6e32_v_f32m1x6': dict(shape='lseg6', fn='rv_vlseg6_list'),
    'qcp_p_vmand_mm_b32': M('rv_vmand_list', ['a2', 'a0', 'a1']),
    'qcp_p_vmerge_vvm_f32m1': M('rv_vmerge_vvm_list', ['a3', 'a0', 'a1', 'a2']),
    'qcp_p_vmsge_vx_i32m1_b32': M('rv_vmsge_vx_list', ['a2', 'a0', 'a1']),
    'qcp_p_vmslt_vx_i32m1_b32': M('rv_vmslt_vx_list', ['a2', 'a0', 'a1']),
    'qcp_p_vmul_vx_u32m1': M('rv_vmul_vx_i32_list', ['a2', 'a0', 'a1']),      # low 32 bits of the product: same function as the i32 form
    'qcp_p_vreinterpret_v_u32m1_i32m1': dict(shape='whole', fn='rv_vreinterpret'),
    'qcp_p_vse32_v_f32m1': dict(shape='store', fn='rv_vse_f32_list'),
    '__riscv_vsetvlmax_e32m1': dict(shape='vsetvlmax', sew=32, lmul=1),
    '__riscv_vsetvlmax_e32m4': dict(shape='vsetvlmax', sew=32, lmul=4),
    '__riscv_vsetvl_e32m1': dict(shape='vsetvl', sew=32, lmul=1),
})


# v1.2 (NaN-propagation repair variants of E1): self-alias compares, merges
EXTRA_SIGS.update({
    'qcp_p_vmfne_vv_f32m1_b32': 'void qcp_p_vmfne_vv_f32m1_b32(vbool32_t *qcp_r, const vfloat32m1_t *qcp_a0, const vfloat32m1_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vmfeq_vv_f32m1_b32': 'void qcp_p_vmfeq_vv_f32m1_b32(vbool32_t *qcp_r, const vfloat32m1_t *qcp_a0, const vfloat32m1_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vmfne_vv_f32m2_b16': 'void qcp_p_vmfne_vv_f32m2_b16(vbool16_t *qcp_r, const vfloat32m2_t *qcp_a0, const vfloat32m2_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vmfeq_vv_f32m2_b16': 'void qcp_p_vmfeq_vv_f32m2_b16(vbool16_t *qcp_r, const vfloat32m2_t *qcp_a0, const vfloat32m2_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vmfne_vv_f32m4_b8': 'void qcp_p_vmfne_vv_f32m4_b8(vbool8_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vmfeq_vv_f32m4_b8': 'void qcp_p_vmfeq_vv_f32m4_b8(vbool8_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vmfne_vv_f32m8_b4': 'void qcp_p_vmfne_vv_f32m8_b4(vbool4_t *qcp_r, const vfloat32m8_t *qcp_a0, const vfloat32m8_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vmfeq_vv_f32m8_b4': 'void qcp_p_vmfeq_vv_f32m8_b4(vbool4_t *qcp_r, const vfloat32m8_t *qcp_a0, const vfloat32m8_t *qcp_a1, size_t qcp_a2)',
    'qcp_p_vmerge_vvm_f32m4': 'void qcp_p_vmerge_vvm_f32m4(vfloat32m4_t *qcp_r, const vfloat32m4_t *qcp_a0, const vfloat32m4_t *qcp_a1, const vbool8_t *qcp_a2, size_t qcp_a3)',
    'qcp_p_vmerge_vvm_f32m8': 'void qcp_p_vmerge_vvm_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, const vfloat32m8_t *qcp_a1, const vbool4_t *qcp_a2, size_t qcp_a3)',
    'qcp_p_vfmerge_vfm_f32m1': 'void qcp_p_vfmerge_vfm_f32m1(vfloat32m1_t *qcp_r, const vfloat32m1_t *qcp_a0, float qcp_a1, const vbool32_t *qcp_a2, size_t qcp_a3)',
    'qcp_p_vfmerge_vfm_f32m8': 'void qcp_p_vfmerge_vfm_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, float qcp_a1, const vbool4_t *qcp_a2, size_t qcp_a3)',
    'qcp_p_vfmv_v_f_f32m8': 'void qcp_p_vfmv_v_f_f32m8(vfloat32m8_t *qcp_r, float qcp_a0, size_t qcp_a1)',
})
OPS.update({
    'qcp_p_vmfne_vv_f32m1_b32': dict(shape='cmpself', fn='rv_vmfne_vv_list', order=['a2', 'a0', 'a1']),
    'qcp_p_vmfeq_vv_f32m1_b32': dict(shape='cmpself', fn='rv_vmfeq_vv_list', order=['a2', 'a0', 'a1']),
    'qcp_p_vmfne_vv_f32m2_b16': dict(shape='cmpself', fn='rv_vmfne_vv_list', order=['a2', 'a0', 'a1']),
    'qcp_p_vmfeq_vv_f32m2_b16': dict(shape='cmpself', fn='rv_vmfeq_vv_list', order=['a2', 'a0', 'a1']),
    'qcp_p_vmfne_vv_f32m4_b8': dict(shape='cmpself', fn='rv_vmfne_vv_list', order=['a2', 'a0', 'a1']),
    'qcp_p_vmfeq_vv_f32m4_b8': dict(shape='cmpself', fn='rv_vmfeq_vv_list', order=['a2', 'a0', 'a1']),
    'qcp_p_vmfne_vv_f32m8_b4': dict(shape='cmpself', fn='rv_vmfne_vv_list', order=['a2', 'a0', 'a1']),
    'qcp_p_vmfeq_vv_f32m8_b4': dict(shape='cmpself', fn='rv_vmfeq_vv_list', order=['a2', 'a0', 'a1']),
    'qcp_p_vmerge_vvm_f32m4': M('rv_vmerge_vvm_list', ['a3', 'a0', 'a1', 'a2']),
    'qcp_p_vmerge_vvm_f32m8': M('rv_vmerge_vvm_list', ['a3', 'a0', 'a1', 'a2']),
    'qcp_p_vfmerge_vfm_f32m1': M('rv_vfmerge_vfm_list', ['a3', 'a0', 'a1', 'a2']),
    'qcp_p_vfmerge_vfm_f32m8': M('rv_vfmerge_vfm_list', ['a3', 'a0', 'a1', 'a2']),
    'qcp_p_vfmv_v_f_f32m8': M('rv_vfmv_v_f_list', ['a1', 'a0']),
})


# v1.3 (c05 maxpool NaN repair: bit adapter)
EXTRA_SIGS.update({
    'qcp_p_vreinterpret_v_f32m8_u32m8': 'void qcp_p_vreinterpret_v_f32m8_u32m8(vuint32m8_t *qcp_r, const vfloat32m8_t *qcp_a0)',
    'qcp_p_vreinterpret_v_u32m8_f32m8': 'void qcp_p_vreinterpret_v_u32m8_f32m8(vfloat32m8_t *qcp_r, const vuint32m8_t *qcp_a0)',
    'qcp_p_vle32_v_u32m8': 'void qcp_p_vle32_v_u32m8(vuint32m8_t *qcp_r, const uint32_t *qcp_a0, size_t qcp_a1)',
})
OPS.update({
    'qcp_p_vreinterpret_v_f32m8_u32m8': dict(shape='whole', fn='rv_vreinterpret'),
    'qcp_p_vreinterpret_v_u32m8_f32m8': dict(shape='whole', fn='rv_vreinterpret'),
    'qcp_p_vle32_v_u32m8': dict(shape='load', fn='rv_vle_u32_list'),
})


# v1.6: E1 c08-c18 additions. Signatures mechanically collected from approved lowering.
EXTRA_SIGS.update({'qcp_p_copy_vuint32m2x2_t': 'void qcp_p_copy_vuint32m2x2_t(vuint32m2x2_t *qcp_r, const vuint32m2x2_t *qcp_a)', 'qcp_p_vle32_v_u32m1': 'void qcp_p_vle32_v_u32m1(vuint32m1_t *qcp_r, const uint32_t * qcp_a0, size_t qcp_a1)', 'qcp_p_vle32_v_u32m2': 'void qcp_p_vle32_v_u32m2(vuint32m2_t *qcp_r, const uint32_t * qcp_a0, size_t qcp_a1)', 'qcp_p_vmv_v_x_u32m1': 'void qcp_p_vmv_v_x_u32m1(vuint32m1_t *qcp_r, unsigned int qcp_a0, size_t qcp_a1)', 'qcp_p_vmv_v_x_u32m2': 'void qcp_p_vmv_v_x_u32m2(vuint32m2_t *qcp_r, unsigned int qcp_a0, size_t qcp_a1)', 'qcp_p_vse32_v_u32m1': 'void qcp_p_vse32_v_u32m1(uint32_t * qcp_a0, const vuint32m1_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vset_v_u32m2_u32m2x2': 'void qcp_p_vset_v_u32m2_u32m2x2(vuint32m2x2_t *qcp_r, const vuint32m2x2_t *qcp_a0, size_t qcp_a1, const vuint32m2_t *qcp_a2)', 'qcp_p_vsseg2e32_v_u32m2x2': 'void qcp_p_vsseg2e32_v_u32m2x2(uint32_t * qcp_a0, const vuint32m2x2_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vundefined_u32m2x2': 'void qcp_p_vundefined_u32m2x2(vuint32m2x2_t *qcp_r)', 'qcp_p_copy_vint16m8_t': 'void qcp_p_copy_vint16m8_t(vint16m8_t *qcp_r, const vint16m8_t *qcp_a)', 'qcp_p_copy_vint8m4_t': 'void qcp_p_copy_vint8m4_t(vint8m4_t *qcp_r, const vint8m4_t *qcp_a)', 'qcp_p_vle8_v_i8m4': 'void qcp_p_vle8_v_i8m4(vint8m4_t *qcp_r, const int8_t * qcp_a0, size_t qcp_a1)', 'qcp_p_vnclip_wx_i8m4': 'void qcp_p_vnclip_wx_i8m4(vint8m4_t *qcp_r, const vint16m8_t *qcp_a0, size_t qcp_a1, size_t qcp_a2, size_t qcp_a3)', 'qcp_p_vsadd_vx_i8m4': 'void qcp_p_vsadd_vx_i8m4(vint8m4_t *qcp_r, const vint8m4_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)', 'qcp_p_vse8_v_i8m4': 'void qcp_p_vse8_v_i8m4(int8_t * qcp_a0, const vint8m4_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vsmul_vx_i16m8': 'void qcp_p_vsmul_vx_i16m8(vint16m8_t *qcp_r, const vint16m8_t *qcp_a0, short qcp_a1, size_t qcp_a2, size_t qcp_a3)', 'qcp_p_vwsub_vx_i16m8': 'void qcp_p_vwsub_vx_i16m8(vint16m8_t *qcp_r, const vint8m4_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)', 'qcp_p_copy_vint8m2_t': 'void qcp_p_copy_vint8m2_t(vint8m2_t *qcp_r, const vint8m2_t *qcp_a)', 'qcp_p_vfcvt_f_x_v_f32m8': 'void qcp_p_vfcvt_f_x_v_f32m8(vfloat32m8_t *qcp_r, const vint32m8_t *qcp_a0, size_t qcp_a1)', 'qcp_p_vfmadd_vf_f32m8': 'void qcp_p_vfmadd_vf_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, float qcp_a1, const vfloat32m8_t *qcp_a2, size_t qcp_a3)', 'qcp_p_vfncvt_x_f_w_i16m4': 'void qcp_p_vfncvt_x_f_w_i16m4(vint16m4_t *qcp_r, const vfloat32m8_t *qcp_a0, size_t qcp_a1)', 'qcp_p_vle8_v_i8m2': 'void qcp_p_vle8_v_i8m2(vint8m2_t *qcp_r, const int8_t * qcp_a0, size_t qcp_a1)', 'qcp_p_vmax_vx_i8m2': 'void qcp_p_vmax_vx_i8m2(vint8m2_t *qcp_r, const vint8m2_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)', 'qcp_p_vmin_vx_i8m2': 'void qcp_p_vmin_vx_i8m2(vint8m2_t *qcp_r, const vint8m2_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)', 'qcp_p_vnclip_wx_i8m2': 'void qcp_p_vnclip_wx_i8m2(vint8m2_t *qcp_r, const vint16m4_t *qcp_a0, size_t qcp_a1, size_t qcp_a2, size_t qcp_a3)', 'qcp_p_vse8_v_i8m2': 'void qcp_p_vse8_v_i8m2(int8_t * qcp_a0, const vint8m2_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vwmul_vv_i32m8': 'void qcp_p_vwmul_vv_i32m8(vint32m8_t *qcp_r, const vint16m4_t *qcp_a0, const vint16m4_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vwsub_vx_i16m4': 'void qcp_p_vwsub_vx_i16m4(vint16m4_t *qcp_r, const vint8m2_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)', 'qcp_p_vmerge_vxm_i16m8': 'void qcp_p_vmerge_vxm_i16m8(vint16m8_t *qcp_r, const vint16m8_t *qcp_a0, short qcp_a1, const vbool2_t *qcp_a2, size_t qcp_a3)', 'qcp_p_vmsgt_vx_i8m4_b2': 'void qcp_p_vmsgt_vx_i8m4_b2(vbool2_t *qcp_r, const vint8m4_t *qcp_a0, signed char qcp_a1, size_t qcp_a2)', 'qcp_p_vmv_v_x_i16m8': 'void qcp_p_vmv_v_x_i16m8(vint16m8_t *qcp_r, short qcp_a0, size_t qcp_a1)', 'qcp_p_vsadd_vx_i16m8': 'void qcp_p_vsadd_vx_i16m8(vint16m8_t *qcp_r, const vint16m8_t *qcp_a0, short qcp_a1, size_t qcp_a2)', 'qcp_p_vsll_vx_i16m8': 'void qcp_p_vsll_vx_i16m8(vint16m8_t *qcp_r, const vint16m8_t *qcp_a0, size_t qcp_a1, size_t qcp_a2)', 'qcp_p_vsmul_vv_i16m8': 'void qcp_p_vsmul_vv_i16m8(vint16m8_t *qcp_r, const vint16m8_t *qcp_a0, const vint16m8_t *qcp_a1, size_t qcp_a2, size_t qcp_a3)', 'qcp_p_vand_vx_i32m8': 'void qcp_p_vand_vx_i32m8(vint32m8_t *qcp_r, const vint32m8_t *qcp_a0, int qcp_a1, size_t qcp_a2)', 'qcp_p_vfcvt_x_f_v_i32m8': 'void qcp_p_vfcvt_x_f_v_i32m8(vint32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, size_t qcp_a1)', 'qcp_p_vfsgnj_vv_f32m8_mu': 'void qcp_p_vfsgnj_vv_f32m8_mu(vfloat32m8_t *qcp_r, const vbool4_t *qcp_a0, const vfloat32m8_t *qcp_a1, const vfloat32m8_t *qcp_a2, const vfloat32m8_t *qcp_a3, size_t qcp_a4)', 'qcp_p_vmsle_vx_i32m8_b4': 'void qcp_p_vmsle_vx_i32m8_b4(vbool4_t *qcp_r, const vint32m8_t *qcp_a0, int qcp_a1, size_t qcp_a2)', 'qcp_p_vreinterpret_v_f32m8_i32m8': 'void qcp_p_vreinterpret_v_f32m8_i32m8(vint32m8_t *qcp_r, const vfloat32m8_t *qcp_a0)', 'qcp_p_copy_vuint16m4_t': 'void qcp_p_copy_vuint16m4_t(vuint16m4_t *qcp_r, const vuint16m4_t *qcp_a)', 'qcp_p_vadd_vv_u16m4': 'void qcp_p_vadd_vv_u16m4(vuint16m4_t *qcp_r, const vuint16m4_t *qcp_a0, const vuint16m4_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vadd_vv_u32m8': 'void qcp_p_vadd_vv_u32m8(vuint32m8_t *qcp_r, const vuint32m8_t *qcp_a0, const vuint32m8_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vle8_v_u8m2': 'void qcp_p_vle8_v_u8m2(vuint8m2_t *qcp_r, const uint8_t * qcp_a0, size_t qcp_a1)', 'qcp_p_vmv_v_x_u16m4': 'void qcp_p_vmv_v_x_u16m4(vuint16m4_t *qcp_r, unsigned short qcp_a0, size_t qcp_a1)', 'qcp_p_vwaddu_vv_u16m4': 'void qcp_p_vwaddu_vv_u16m4(vuint16m4_t *qcp_r, const vuint8m2_t *qcp_a0, const vuint8m2_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vwaddu_wv_u32m8': 'void qcp_p_vwaddu_wv_u32m8(vuint32m8_t *qcp_r, const vuint32m8_t *qcp_a0, const vuint16m4_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vzext_vf2_u16m4': 'void qcp_p_vzext_vf2_u16m4(vuint16m4_t *qcp_r, const vuint8m2_t *qcp_a0, size_t qcp_a1)', 'qcp_p_vget_v_u32m2x2_u32m2': 'void qcp_p_vget_v_u32m2x2_u32m2(vuint32m2_t *qcp_r, const vuint32m2x2_t *qcp_a0, size_t qcp_a1)', 'qcp_p_vget_v_u32m2x3_u32m2': 'void qcp_p_vget_v_u32m2x3_u32m2(vuint32m2_t *qcp_r, const vuint32m2x3_t *qcp_a0, size_t qcp_a1)', 'qcp_p_vget_v_u32m2x4_u32m2': 'void qcp_p_vget_v_u32m2x4_u32m2(vuint32m2_t *qcp_r, const vuint32m2x4_t *qcp_a0, size_t qcp_a1)', 'qcp_p_vlse32_v_u32m2': 'void qcp_p_vlse32_v_u32m2(vuint32m2_t *qcp_r, const uint32_t * qcp_a0, long long qcp_a1, size_t qcp_a2)', 'qcp_p_vlsseg2e32_v_u32m2x2': 'void qcp_p_vlsseg2e32_v_u32m2x2(vuint32m2x2_t *qcp_r, const uint32_t * qcp_a0, long long qcp_a1, size_t qcp_a2)', 'qcp_p_vlsseg3e32_v_u32m2x3': 'void qcp_p_vlsseg3e32_v_u32m2x3(vuint32m2x3_t *qcp_r, const uint32_t * qcp_a0, long long qcp_a1, size_t qcp_a2)', 'qcp_p_vlsseg4e32_v_u32m2x4': 'void qcp_p_vlsseg4e32_v_u32m2x4(vuint32m2x4_t *qcp_r, const uint32_t * qcp_a0, long long qcp_a1, size_t qcp_a2)', 'qcp_p_vse32_v_u32m2': 'void qcp_p_vse32_v_u32m2(uint32_t * qcp_a0, const vuint32m2_t *qcp_a1, size_t qcp_a2)', 'qcp_p_copy_vint32m8_t': 'void qcp_p_copy_vint32m8_t(vint32m8_t *qcp_r, const vint32m8_t *qcp_a)', 'qcp_p_vmacc_vx_i32m8': 'void qcp_p_vmacc_vx_i32m8(vint32m8_t *qcp_r, const vint32m8_t *qcp_a0, int qcp_a1, const vint32m8_t *qcp_a2, size_t qcp_a3)', 'qcp_p_vmadd_vx_i32m8': 'void qcp_p_vmadd_vx_i32m8(vint32m8_t *qcp_r, const vint32m8_t *qcp_a0, int qcp_a1, const vint32m8_t *qcp_a2, size_t qcp_a3)', 'qcp_p_vmv_v_x_i32m8': 'void qcp_p_vmv_v_x_i32m8(vint32m8_t *qcp_r, int qcp_a0, size_t qcp_a1)', 'qcp_p_vnclip_wx_i16m4': 'void qcp_p_vnclip_wx_i16m4(vint16m4_t *qcp_r, const vint32m8_t *qcp_a0, size_t qcp_a1, size_t qcp_a2, size_t qcp_a3)', 'qcp_p_vsext_vf4_i32m8': 'void qcp_p_vsext_vf4_i32m8(vint32m8_t *qcp_r, const vint8m2_t *qcp_a0, size_t qcp_a1)', 'qcp_p_copy_vuint8m2_t': 'void qcp_p_copy_vuint8m2_t(vuint8m2_t *qcp_r, const vuint8m2_t *qcp_a)', 'qcp_p_vmaxu_vx_u8m2': 'void qcp_p_vmaxu_vx_u8m2(vuint8m2_t *qcp_r, const vuint8m2_t *qcp_a0, unsigned char qcp_a1, size_t qcp_a2)', 'qcp_p_vminu_vx_u8m2': 'void qcp_p_vminu_vx_u8m2(vuint8m2_t *qcp_r, const vuint8m2_t *qcp_a0, unsigned char qcp_a1, size_t qcp_a2)', 'qcp_p_vnclipu_wx_u8m2': 'void qcp_p_vnclipu_wx_u8m2(vuint8m2_t *qcp_r, const vuint16m4_t *qcp_a0, size_t qcp_a1, size_t qcp_a2, size_t qcp_a3)', 'qcp_p_vnsra_wx_i16m4': 'void qcp_p_vnsra_wx_i16m4(vint16m4_t *qcp_r, const vint32m8_t *qcp_a0, size_t qcp_a1, size_t qcp_a2)', 'qcp_p_vreinterpret_v_i16m4_u16m4': 'void qcp_p_vreinterpret_v_i16m4_u16m4(vuint16m4_t *qcp_r, const vint16m4_t *qcp_a0)', 'qcp_p_vreinterpret_v_u32m8_i32m8': 'void qcp_p_vreinterpret_v_u32m8_i32m8(vint32m8_t *qcp_r, const vuint32m8_t *qcp_a0)', 'qcp_p_vse8_v_u8m2': 'void qcp_p_vse8_v_u8m2(uint8_t * qcp_a0, const vuint8m2_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vzext_vf2_u32m8': 'void qcp_p_vzext_vf2_u32m8(vuint32m8_t *qcp_r, const vuint16m4_t *qcp_a0, size_t qcp_a1)', 'qcp_p_vzext_vf4_u32m8': 'void qcp_p_vzext_vf4_u32m8(vuint32m8_t *qcp_r, const vuint8m2_t *qcp_a0, size_t qcp_a1)', 'qcp_p_copy_vint16m4_t': 'void qcp_p_copy_vint16m4_t(vint16m4_t *qcp_r, const vint16m4_t *qcp_a)', 'qcp_p_vadd_vv_i32m8': 'void qcp_p_vadd_vv_i32m8(vint32m8_t *qcp_r, const vint32m8_t *qcp_a0, const vint32m8_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vle32_v_i32m8': 'void qcp_p_vle32_v_i32m8(vint32m8_t *qcp_r, const int * qcp_a0, size_t qcp_a1)', 'qcp_p_vmv_v_x_i16m4': 'void qcp_p_vmv_v_x_i16m4(vint16m4_t *qcp_r, short qcp_a0, size_t qcp_a1)', 'qcp_p_vse32_v_i32m8': 'void qcp_p_vse32_v_i32m8(int32_t * qcp_a0, const vint32m8_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vwadd_wv_i16m4': 'void qcp_p_vwadd_wv_i16m4(vint16m4_t *qcp_r, const vint16m4_t *qcp_a0, const vint8m2_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vwadd_wv_i32m8': 'void qcp_p_vwadd_wv_i32m8(vint32m8_t *qcp_r, const vint32m8_t *qcp_a0, const vint16m4_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vadd_vx_u32m8': 'void qcp_p_vadd_vx_u32m8(vuint32m8_t *qcp_r, const vuint32m8_t *qcp_a0, unsigned int qcp_a1, size_t qcp_a2)', 'qcp_p_vand_vx_u16m4': 'void qcp_p_vand_vx_u16m4(vuint16m4_t *qcp_r, const vuint16m4_t *qcp_a0, unsigned short qcp_a1, size_t qcp_a2)', 'qcp_p_vand_vx_u32m8': 'void qcp_p_vand_vx_u32m8(vuint32m8_t *qcp_r, const vuint32m8_t *qcp_a0, unsigned int qcp_a1, size_t qcp_a2)', 'qcp_p_vfabs_v_f32m8': 'void qcp_p_vfabs_v_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, size_t qcp_a1)', 'qcp_p_vfmul_vf_f32m8': 'void qcp_p_vfmul_vf_f32m8(vfloat32m8_t *qcp_r, const vfloat32m8_t *qcp_a0, float qcp_a1, size_t qcp_a2)', 'qcp_p_vmaxu_vx_u32m8': 'void qcp_p_vmaxu_vx_u32m8(vuint32m8_t *qcp_r, const vuint32m8_t *qcp_a0, unsigned int qcp_a1, size_t qcp_a2)', 'qcp_p_vnsrl_wx_u16m4': 'void qcp_p_vnsrl_wx_u16m4(vuint16m4_t *qcp_r, const vuint32m8_t *qcp_a0, size_t qcp_a1, size_t qcp_a2)', 'qcp_p_vor_vv_u16m4': 'void qcp_p_vor_vv_u16m4(vuint16m4_t *qcp_r, const vuint16m4_t *qcp_a0, const vuint16m4_t *qcp_a1, size_t qcp_a2)', 'qcp_p_vse16_v_u16m4': 'void qcp_p_vse16_v_u16m4(uint16_t * qcp_a0, const vuint16m4_t *qcp_a1, size_t qcp_a2)', '__riscv_vsetvl_e8m2': 'size_t __riscv_vsetvl_e8m2(size_t avl)', '__riscv_vsetvl_e8m4': 'size_t __riscv_vsetvl_e8m4(size_t avl)', '__riscv_vsetvlmax_e32m8': 'size_t __riscv_vsetvlmax_e32m8(void)', '__riscv_vsetvlmax_e16m8': 'size_t __riscv_vsetvlmax_e16m8(void)', '__riscv_vsetvlmax_e8m2': 'size_t __riscv_vsetvlmax_e8m2(void)', '__riscv_vsetvlmax_e32m2': 'size_t __riscv_vsetvlmax_e32m2(void)', 'qcp_p_vsadd_vx_i16m4': 'void qcp_p_vsadd_vx_i16m4(vint16m4_t *qcp_r, const vint16m4_t *qcp_a0, short qcp_a1, size_t qcp_a2)', 'qcp_p_vmax_vx_i16m4': 'void qcp_p_vmax_vx_i16m4(vint16m4_t *qcp_r, const vint16m4_t *qcp_a0, short qcp_a1, size_t qcp_a2)', 'qcp_p_vrsub_vx_i16m8': 'void qcp_p_vrsub_vx_i16m8(vint16m8_t *qcp_r, const vint16m8_t *qcp_a0, short qcp_a1, size_t qcp_a2)'})
OPS.update({'qcp_p_copy_vuint32m2x2_t': {'shape': 'copy'}, 'qcp_p_vle32_v_u32m1': {'shape': 'load', 'fn': 'rv_vle_u32_list'}, 'qcp_p_vle32_v_u32m2': {'shape': 'load', 'fn': 'rv_vle_u32_list'}, 'qcp_p_vmv_v_x_u32m1': {'shape': 'map', 'fn': 'rv_vmv_v_x_u32_list', 'order': ['a1', 'a0']}, 'qcp_p_vmv_v_x_u32m2': {'shape': 'map', 'fn': 'rv_vmv_v_x_u32_list', 'order': ['a1', 'a0']}, 'qcp_p_vse32_v_u32m1': {'shape': 'store', 'fn': 'rv_vse_u32_list'}, 'qcp_p_vset_v_u32m2_u32m2x2': {'shape': 'vset', 'fn': 'rv_vset_list'}, 'qcp_p_vsseg2e32_v_u32m2x2': {'shape': 'sseg', 'fn': 'rv_vsseg_list', 'nf': 2}, 'qcp_p_vundefined_u32m2x2': {'shape': 'undefined', 'fn': 'rv_vundefined'}, 'qcp_p_copy_vint16m8_t': {'shape': 'copy'}, 'qcp_p_copy_vint8m4_t': {'shape': 'copy'}, 'qcp_p_vle8_v_i8m4': {'shape': 'load', 'fn': 'rv_vle_s8_list'}, 'qcp_p_vnclip_wx_i8m4': {'shape': 'map', 'fn': 'rv_vnclip_16_8_general_list', 'order': ['a3', 'a0', 'a1', 'a2'], 'req': '0 <= qcp_a2 && qcp_a2 <= 3'}, 'qcp_p_vsadd_vx_i8m4': {'shape': 'map', 'fn': 'rv_vsadd8_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vse8_v_i8m4': {'shape': 'store', 'fn': 'rv_vse_s8_list'}, 'qcp_p_vsmul_vx_i16m8': {'shape': 'map', 'fn': 'rv_vsmul16_vx_list', 'order': ['a3', 'a0', 'a1', 'a2'], 'req': '0 <= qcp_a2 && qcp_a2 <= 3'}, 'qcp_p_vwsub_vx_i16m8': {'shape': 'map', 'fn': 'rv_vwsub8_16_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_copy_vint8m2_t': {'shape': 'copy'}, 'qcp_p_vfcvt_f_x_v_f32m8': {'shape': 'map', 'fn': 'rv_vfcvt_f_x_list', 'order': ['a1', 'a0']}, 'qcp_p_vfmadd_vf_f32m8': {'shape': 'map', 'fn': 'rv_vfmadd_vf_list', 'order': ['a3', 'a0', 'a2', 'a1']}, 'qcp_p_vfncvt_x_f_w_i16m4': {'shape': 'map', 'fn': 'rv_vfncvt_x_f_16_list', 'order': ['a1', 'a0']}, 'qcp_p_vle8_v_i8m2': {'shape': 'load', 'fn': 'rv_vle_s8_list'}, 'qcp_p_vmax_vx_i8m2': {'shape': 'map', 'fn': 'rv_vmax_s8_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vmin_vx_i8m2': {'shape': 'map', 'fn': 'rv_vmin_s8_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vnclip_wx_i8m2': {'shape': 'map', 'fn': 'rv_vnclip_16_8_general_list', 'order': ['a3', 'a0', 'a1', 'a2'], 'req': '0 <= qcp_a2 && qcp_a2 <= 3'}, 'qcp_p_vse8_v_i8m2': {'shape': 'store', 'fn': 'rv_vse_s8_list'}, 'qcp_p_vwmul_vv_i32m8': {'shape': 'map', 'fn': 'rv_vwmul16_32_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vwsub_vx_i16m4': {'shape': 'map', 'fn': 'rv_vwsub8_16_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vmerge_vxm_i16m8': {'shape': 'map', 'fn': 'rv_vmerge_vxm16_list', 'order': ['a3', 'a0', 'a1', 'a2']}, 'qcp_p_vmsgt_vx_i8m4_b2': {'shape': 'map', 'fn': 'rv_vmsgt_s8_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vmv_v_x_i16m8': {'shape': 'map', 'fn': 'rv_vmv_v_x_u16_list', 'order': ['a1', 'a0']}, 'qcp_p_vsadd_vx_i16m8': {'shape': 'map', 'fn': 'rv_vsadd16_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vsll_vx_i16m8': {'shape': 'map', 'fn': 'rv_vsll16_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vsmul_vv_i16m8': {'shape': 'map', 'fn': 'rv_vsmul16_vv_list', 'order': ['a3', 'a0', 'a1', 'a2'], 'req': '0 <= qcp_a2 && qcp_a2 <= 3'}, 'qcp_p_vand_vx_i32m8': {'shape': 'map', 'fn': 'rv_vand_vx_u32_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vfcvt_x_f_v_i32m8': {'shape': 'map', 'fn': 'rv_vfcvt_x_f_list', 'order': ['a1', 'a0']}, 'qcp_p_vfsgnj_vv_f32m8_mu': {'shape': 'mu', 'fn': 'rv_vfsgnj_mu_list'}, 'qcp_p_vmsle_vx_i32m8_b4': {'shape': 'map', 'fn': 'rv_vmsle_s32_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vreinterpret_v_f32m8_i32m8': {'shape': 'whole', 'fn': 'rv_vreinterpret'}, 'qcp_p_copy_vuint16m4_t': {'shape': 'copy'}, 'qcp_p_vadd_vv_u16m4': {'shape': 'map', 'fn': 'rv_vadd_vv_u16_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vadd_vv_u32m8': {'shape': 'map', 'fn': 'rv_vadd_vv_u32_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vle8_v_u8m2': {'shape': 'load', 'fn': 'rv_vle_u8_list'}, 'qcp_p_vmv_v_x_u16m4': {'shape': 'map', 'fn': 'rv_vmv_v_x_u16_list', 'order': ['a1', 'a0']}, 'qcp_p_vwaddu_vv_u16m4': {'shape': 'map', 'fn': 'rv_vwaddu8_16_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vwaddu_wv_u32m8': {'shape': 'map', 'fn': 'rv_vwaddu32_16_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vzext_vf2_u16m4': {'shape': 'map', 'fn': 'rv_vzext8_list', 'order': ['a1', 'a0']}, 'qcp_p_vget_v_u32m2x2_u32m2': {'shape': 'vget', 'fn': 'rv_vget_list'}, 'qcp_p_vget_v_u32m2x3_u32m2': {'shape': 'vget', 'fn': 'rv_vget_list'}, 'qcp_p_vget_v_u32m2x4_u32m2': {'shape': 'vget', 'fn': 'rv_vget_list'}, 'qcp_p_vlse32_v_u32m2': {'shape': 'strided', 'fn': 'rv_strided_tuple', 'nf': 1}, 'qcp_p_vlsseg2e32_v_u32m2x2': {'shape': 'strided', 'fn': 'rv_strided_tuple', 'nf': 2}, 'qcp_p_vlsseg3e32_v_u32m2x3': {'shape': 'strided', 'fn': 'rv_strided_tuple', 'nf': 3}, 'qcp_p_vlsseg4e32_v_u32m2x4': {'shape': 'strided', 'fn': 'rv_strided_tuple', 'nf': 4}, 'qcp_p_vse32_v_u32m2': {'shape': 'store', 'fn': 'rv_vse_u32_list'}, 'qcp_p_copy_vint32m8_t': {'shape': 'copy'}, 'qcp_p_vmacc_vx_i32m8': {'shape': 'map', 'fn': 'rv_vmacc32_list', 'order': ['a3', 'a0', 'a2', 'a1']}, 'qcp_p_vmadd_vx_i32m8': {'shape': 'map', 'fn': 'rv_vmadd32_list', 'order': ['a3', 'a0', 'a2', 'a1']}, 'qcp_p_vmv_v_x_i32m8': {'shape': 'map', 'fn': 'rv_vmv_v_x_u32_list', 'order': ['a1', 'a0']}, 'qcp_p_vnclip_wx_i16m4': {'shape': 'map', 'fn': 'rv_vnclip_32_16_general_list', 'order': ['a3', 'a0', 'a1', 'a2'], 'req': '0 <= qcp_a2 && qcp_a2 <= 3'}, 'qcp_p_vsext_vf4_i32m8': {'shape': 'map', 'fn': 'rv_vsext_vf4_list', 'order': ['a1', 'a0']}, 'qcp_p_copy_vuint8m2_t': {'shape': 'copy'}, 'qcp_p_vmaxu_vx_u8m2': {'shape': 'map', 'fn': 'rv_vmax_u8_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vminu_vx_u8m2': {'shape': 'map', 'fn': 'rv_vmin_u8_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vnclipu_wx_u8m2': {'shape': 'map', 'fn': 'rv_vnclipu_16_8_general_list', 'order': ['a3', 'a0', 'a1', 'a2'], 'req': '0 <= qcp_a2 && qcp_a2 <= 3'}, 'qcp_p_vnsra_wx_i16m4': {'shape': 'map', 'fn': 'rv_vnsra_32_16_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vreinterpret_v_i16m4_u16m4': {'shape': 'whole', 'fn': 'rv_vreinterpret'}, 'qcp_p_vreinterpret_v_u32m8_i32m8': {'shape': 'whole', 'fn': 'rv_vreinterpret'}, 'qcp_p_vse8_v_u8m2': {'shape': 'store', 'fn': 'rv_vse_u8_list'}, 'qcp_p_vzext_vf2_u32m8': {'shape': 'map', 'fn': 'rv_vzext16_list', 'order': ['a1', 'a0']}, 'qcp_p_vzext_vf4_u32m8': {'shape': 'map', 'fn': 'rv_vzext8_list', 'order': ['a1', 'a0']}, 'qcp_p_copy_vint16m4_t': {'shape': 'copy'}, 'qcp_p_vadd_vv_i32m8': {'shape': 'map', 'fn': 'rv_vadd_vv_u32_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vle32_v_i32m8': {'shape': 'load', 'fn': 'rv_vle_s32_list'}, 'qcp_p_vmv_v_x_i16m4': {'shape': 'map', 'fn': 'rv_vmv_v_x_u16_list', 'order': ['a1', 'a0']}, 'qcp_p_vse32_v_i32m8': {'shape': 'store', 'fn': 'rv_vse_s32_list'}, 'qcp_p_vwadd_wv_i16m4': {'shape': 'map', 'fn': 'rv_vwadd_wv_i16_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vwadd_wv_i32m8': {'shape': 'map', 'fn': 'rv_vwadd_wv_i32_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vadd_vx_u32m8': {'shape': 'map', 'fn': 'rv_vadd_vx_i32_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vand_vx_u16m4': {'shape': 'map', 'fn': 'rv_vand_vx_u16_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vand_vx_u32m8': {'shape': 'map', 'fn': 'rv_vand_vx_u32_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vfabs_v_f32m8': {'shape': 'map', 'fn': 'rv_vfabs_list', 'order': ['a1', 'a0']}, 'qcp_p_vfmul_vf_f32m8': {'shape': 'map', 'fn': 'rv_vfmul_vf_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vmaxu_vx_u32m8': {'shape': 'map', 'fn': 'rv_vmax_u32_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vnsrl_wx_u16m4': {'shape': 'map', 'fn': 'rv_vnsrl_32_16_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vor_vv_u16m4': {'shape': 'map', 'fn': 'rv_vor_vv_u16_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vse16_v_u16m4': {'shape': 'store', 'fn': 'rv_vse_u16_list'}, '__riscv_vsetvl_e8m2': {'shape': 'vsetvl', 'sew': 8, 'lmul': 2}, '__riscv_vsetvl_e8m4': {'shape': 'vsetvl', 'sew': 8, 'lmul': 4}, '__riscv_vsetvlmax_e32m8': {'shape': 'vsetvlmax', 'sew': 32, 'lmul': 8}, '__riscv_vsetvlmax_e16m8': {'shape': 'vsetvlmax', 'sew': 16, 'lmul': 8}, '__riscv_vsetvlmax_e8m2': {'shape': 'vsetvlmax', 'sew': 8, 'lmul': 2}, '__riscv_vsetvlmax_e32m2': {'shape': 'vsetvlmax', 'sew': 32, 'lmul': 2}, 'qcp_p_vsadd_vx_i16m4': {'shape': 'map', 'fn': 'rv_vsadd16_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vmax_vx_i16m4': {'shape': 'map', 'fn': 'rv_vmax_s16_list', 'order': ['a2', 'a0', 'a1']}, 'qcp_p_vrsub_vx_i16m8': {'shape': 'map', 'fn': 'rv_vrsub16_list', 'order': ['a2', 'a0', 'a1']}})

# v1.6.2: unsigned64 entry points for size_t callers (GCC/Clang LP64 conversion policy).
# The original signed64 provider declarations and specifications are left unchanged.
for _name, _op in list(OPS.items()):
    if _op['shape'] == 'strided':
        _alias = _name + '_ustride'
        EXTRA_SIGS[_alias] = EXTRA_SIGS[_name].replace(_name + '(', _alias + '(').replace('long long qcp_a1', 'size_t qcp_a1')
        OPS[_alias] = dict(_op, fn='rv_ustrided_tuple', unsigned_stride=True)

# v1.6.3: byte-strided u32m2 stores; preserve all earlier providers.
for _unsigned in (False, True):
    _name = 'qcp_p_vsse32_v_u32m2' + ('_ustride' if _unsigned else '')
    EXTRA_SIGS[_name] = 'void %s(uint32_t *qcp_a0, %s qcp_a1, const vuint32m2_t *qcp_a2, size_t qcp_a3)' % (_name, 'size_t' if _unsigned else 'long long')
    OPS[_name] = dict(shape='sstore', fn='rv_uvsse32_ok' if _unsigned else 'rv_vsse32_ok', unsigned_stride=_unsigned)

# signatures: taken from the packages' prototypes (inventory.json), first occurrence
def load_sigs(inv_path):
    inv = json.load(open(inv_path))
    sigs = {}
    for k, e in inv['functions'].items():
        if e['isa'] == 'rvv':
            sigs[e['function']] = e['entries'][0]['signature']
    sigs.update(EXTRA_SIGS)
    return sigs


def parse_sig(sig):
    m = re.match(r'^(.*?)\b(\w+)\s*\((.*)\)$', sig)
    ret, name, params = m.group(1).strip(), m.group(2), m.group(3)
    ps = []
    if params.strip() in ('', 'void'):
        return ret, name, ps
    for p in params.split(','):
        p = p.strip()
        mm = re.match(r'^(const\s+)?(.*?)(\s*\*\s*|\s+)(\w+)$', p)
        const, ty, sep, nm = mm.group(1), mm.group(2).strip(), mm.group(3), mm.group(4)
        ps.append(dict(ctype=ty, ptr='*' in sep, name=nm, const=bool(const)))
    return ret, name, ps


def is_reg(ty):
    return bool(re.match(r'^v(int|uint|float|bool)', ty))


# ------------------------------------------------------------------------------------------------ contract text
def sc_expr(p, vsuffix='@pre'):
    """Coq expression of a scalar argument in an Ensure clause"""
    e = '%s%s' % (p['name'], vsuffix)
    return 'bits32(%s)' % e if p['ctype'] == 'float' else e


def gen_v16_special(sig, spec, ps, vlen):
    sh = spec['shape']
    if sh == 'sstore':
        N = reg_info(ps[2]['ctype'],vlen)[2]
        stride = 'rv_decode_ustride(qcp_a1)' if spec.get('unsigned_stride') else 'qcp_a1'
        bounds = ('b <= (size_t)qcp_a0 && (size_t)qcp_a0 + rv_stride_width(1, qcp_a3) <= b+4*n && '
                  'b <= (size_t)qcp_a0 + rv_stride_last(qcp_a3, %s) && '
                  '(size_t)qcp_a0 + rv_stride_last(qcp_a3, %s) + rv_stride_width(1, qcp_a3) <= b+4*n') % (stride,stride)
        return (sig+'\n/*@ With (b : Z) (n : Z) (L : list Z) (A : list Z)\n'
                f'    Require 0 <= qcp_a3 && qcp_a3 <= {N} && {bounds} &&\n'
                f'      UIntArray::full(b, n, L) * UIntArray::full(qcp_a2->s, {N}, A)\n'
                f'    Ensure exists T, {spec["fn"]}(qcp_a3@pre, (size_t)qcp_a0@pre-b, qcp_a1@pre, A, L, T) &&\n'
                f'      UIntArray::full(b, n, T) * UIntArray::full(qcp_a2@pre->s, {N}, A) */;\n')
    if sh == 'strided':
        fn = spec['fn']
        nf = spec['nf']; N = reg_info(ps[0]['ctype'],vlen)[2] // nf
        bounds = ('b <= (size_t)qcp_a0 && (size_t)qcp_a0 + rv_stride_width(%d, qcp_a2) <= b + 4*n && '
                  'b <= (size_t)qcp_a0 + rv_stride_last(qcp_a2, qcp_a1) && '
                  '(size_t)qcp_a0 + rv_stride_last(qcp_a2, qcp_a1) + rv_stride_width(%d, qcp_a2) <= b + 4*n') % (nf,nf)
        if spec.get('unsigned_stride'):
            bounds = bounds.replace('rv_stride_last(qcp_a2, qcp_a1)', 'rv_stride_last(qcp_a2, rv_decode_ustride(qcp_a1))')
        return (sig+'\n/*@ With (b : Z) (n : Z) (L : list Z)\n'
                f'    Require 0 <= qcp_a2 && qcp_a2 <= {N} && {bounds} &&\n'
                f'      UIntArray::full(b, n, L) * UIntArray::undef_full(qcp_r->s, {nf*N})\n'
                f'    Ensure exists T, Zlength(T) == {nf} * ({N} - qcp_a2@pre) &&\n'
                f'      UIntArray::full(b, n, L) * UIntArray::full(qcp_r@pre->s, {nf*N},\n'
                f'        {fn}({nf}, {N}, qcp_a2@pre, (size_t)qcp_a0@pre - b, qcp_a1@pre, L, T)) */;\n')
    if sh == 'vset':
        N = reg_info(ps[3]['ctype'],vlen)[2]
        return (sig+'\n/*@ With (A : list Z) (B : list Z)\n'
                f'    Require 0 <= qcp_a1 && qcp_a1 < 2 && UIntArray::undef_full(qcp_r->s, {2*N}) *\n'
                f'      UIntArray::full(qcp_a0->s, {2*N}, A) * UIntArray::full(qcp_a2->s, {N}, B)\n'
                f'    Ensure UIntArray::full(qcp_a0@pre->s, {2*N}, A) * UIntArray::full(qcp_a2@pre->s, {N}, B) *\n'
                f'      UIntArray::full(qcp_r@pre->s, {2*N}, rv_vset_list({N}, qcp_a1@pre, A, B)) */;\n')
    if sh == 'sseg':
        N = reg_info(ps[1]['ctype'],vlen)[2]//2
        return (sig+'\n/*@ With (A : list Z)\n'
                f'    Require 0 <= qcp_a2 && qcp_a2 <= {N} && UIntArray::undef_full(qcp_a0, 2 * qcp_a2) * UIntArray::full(qcp_a1->s, {2*N}, A)\n'
                f'    Ensure UIntArray::full(qcp_a1@pre->s, {2*N}, A) *\n'
                f'      UIntArray::full(qcp_a0@pre, 2 * qcp_a2@pre, rv_vsseg_list(2, {N}, qcp_a2@pre, A)) */;\n')
    if sh == 'undefined':
        N = reg_info(ps[0]['ctype'],vlen)[2]
        return (sig+f'\n/*@ Require UIntArray::undef_full(qcp_r->s, {N})\n'
                f'    Ensure exists T, Zlength(T) == {N} && UIntArray::full(qcp_r@pre->s, {N}, rv_vundefined(T)) */;\n')
    if sh == 'mu':
        N=reg_info(ps[2]['ctype'],vlen)[2]
        # c14 repeats maskedoff and sign source; one full resource, explicit equality.
        return (sig+'\n/*@ With (M : list Z) (A : list Z) (B : list Z)\n'
                f'    Require qcp_a1 == qcp_a3 && 0 <= qcp_a4 && qcp_a4 <= {N} &&\n'
                f'      UCharArray::full(qcp_a0->s, {N}, M) * UIntArray::full(qcp_a3->s, {N}, A) *\n'
                f'      UIntArray::full(qcp_a2->s, {N}, B) * UIntArray::undef_full(qcp_r->s, {N})\n'
                f'    Ensure exists T, Zlength(T) == {N} - qcp_a4@pre &&\n'
                f'      UCharArray::full(qcp_a0@pre->s, {N}, M) * UIntArray::full(qcp_a3@pre->s, {N}, A) *\n'
                f'      UIntArray::full(qcp_a2@pre->s, {N}, B) *\n'
                f'      UIntArray::full(qcp_r@pre->s, {N}, app(rv_vfsgnj_mu_list(qcp_a4@pre, M, A, B), T)) */;\n')
    raise ValueError(sh)

def gen_contract(name, spec, ret, ps, vlen):
    """returns (text, coq_fn_decl or None, info dict)"""
    sh = spec['shape']
    nm = {p['name']: p for p in ps}
    sig = '%s %s(%s)' % (ret, name, ', '.join(
        '%s%s%s%s' % ('const ' if p['const'] else '', p['ctype'], ' *' if p['ptr'] else ' ', p['name']) for p in ps))
    if sh == 'vsetvl':
        N = vlen * spec['lmul'] // spec['sew']
        return ('%s\n/*@ With (vf : Z -> Z)\n    Require 0 < avl && vsl_ok(%d, vf) && emp\n'
                '    Ensure __return == vsl_app(vf, avl@pre) && vsl_ok(%d, vf) &&\n'
                '           1 <= __return && __return <= avl@pre && __return <= %d && emp */;\n' % (sig, N, N, N)), None, {}
    if sh == 'cmpself':
        # compare of a register with ITSELF (NaN test): the tool emits op(&m, &v, &v, vl), the same address twice, so the contract takes
        # qcp_a0 == qcp_a1 and one resource (as the library's accumulate-in-place _tu contracts); distinct operands are not covered
        dcell, dpred, N = reg_info(ps[0]['ctype'], vlen)
        scell, spred, N2 = reg_info(ps[1]['ctype'], vlen)
        return ('%s\n/*@ With (A : list Z)\n    Require qcp_a0 == qcp_a1 && 0 <= qcp_a2 && qcp_a2 <= %d &&\n'
                '            %s::undef_full(qcp_r->s, %d) * %s::full(qcp_a1->s, %d, A)\n'
                '    Ensure exists T, Zlength(T) == %d - qcp_a2@pre &&\n           %s::full(qcp_a1@pre->s, %d, A) *\n'
                '           %s::full(qcp_r@pre->s, %d, app(%s(qcp_a2@pre, A, A), T)) */;\n'
                % (sig, N, dpred, N, spred, N2, N, spred, N2, dpred, N, spec['fn'])), None, {}
    if sh == 'vsetvlmax':
        N = vlen * spec['lmul'] // spec['sew']
        return '%s\n/*@ Require emp\n    Ensure __return == %d && emp */;\n' % (sig, N), None, {}
    dest = ps[0] if (ret == 'void' and ps[0]['ptr'] and is_reg(ps[0]['ctype'])) else None

    def regs():
        return [p for p in ps[(1 if dest else 0):] if p['ptr'] and is_reg(p['ctype'])]

    if sh in ('sstore', 'strided', 'vset', 'sseg', 'undefined', 'mu'):
        return gen_v16_special(sig, spec, ps, vlen), None, {}
    if sh == 'copy':
        cell, pred, N = reg_info(dest['ctype'], vlen)
        a = ps[1]['name']
        return ('%s\n/*@ With (V : list Z)\n    Require %s::undef_full(qcp_r->s, %d) * %s::full(%s->s, %d, V)\n'
                '    Ensure %s::full(%s@pre->s, %d, V) * %s::full(qcp_r@pre->s, %d, V) */;\n'
                % (sig, pred, N, pred, a, N, pred, a, N, pred, N)), None, {}
    if sh == 'whole':
        dcell, dpred, N = reg_info(dest['ctype'], vlen)
        scell, spred, N2 = reg_info(ps[1]['ctype'], vlen)
        assert N == N2
        return ('%s\n/*@ With (A : list Z)\n    Require %s::undef_full(qcp_r->s, %d) * %s::full(qcp_a0->s, %d, A)\n'
                '    Ensure %s::full(qcp_a0@pre->s, %d, A) * %s::full(qcp_r@pre->s, %d, rv_vreinterpret(A)) */;\n'
                % (sig, dpred, N, spred, N, spred, N, dpred, N)), None, {}
    if sh == 'map':
        dcell, dpred, N = reg_info(dest['ctype'], vlen)
        order = spec['order']
        # With variables: one list per register input, named in order of appearance
        rg = regs()
        names = {}
        for i, p in enumerate(rg):
            names[p['name']] = 'ABCDEF'[i]
        # arguments of the Coq function
        args = []
        for t in order:
            if t == 'N':
                args.append(str(N))
            elif t in ('a0', 'a1', 'a2', 'a3', 'a4'):
                p = nm['qcp_' + t]
                if p['name'] in names:
                    args.append(names[p['name']])
                elif p['ptr']:
                    raise ValueError(name)
                else:
                    args.append(sc_expr(p))
                    if p['name'] == 'qcp_' + t and t == order[0] and False:
                        pass
        vlname = 'qcp_' + order[0] if order[0] != 'N' else 'qcp_' + order[1]
        # the first token is vl: args[0] must be vl@pre, not a scalar conversion
        vlp = nm[vlname]
        args = [a for a in args]
        if order[0] == 'N':
            args[1] = '%s@pre' % vlname
        else:
            args[0] = '%s@pre' % vlname
        withs = ' '.join('(%s : list Z)' % names[p['name']] for p in rg)
        ins_req = ' * '.join('%s::full(%s->s, %d, %s)' % (reg_info(p['ctype'], vlen)[1], p['name'], reg_info(p['ctype'], vlen)[2], names[p['name']]) for p in rg)
        ins_ens = ' * '.join('%s::full(%s@pre->s, %d, %s)' % (reg_info(p['ctype'], vlen)[1], p['name'], reg_info(p['ctype'], vlen)[2], names[p['name']]) for p in rg)
        extra = (spec.get('req') + ' && ') if spec.get('req') else ''
        txt = ('%s\n/*@ %sRequire %s0 <= %s && %s <= %d && %s::undef_full(qcp_r->s, %d)%s\n'
               '    Ensure exists T, Zlength(T) == %d - %s@pre &&\n           %s%s%s::full(qcp_r@pre->s, %d, app(%s(%s), T)) */;\n'
               % (sig, ('With ' + withs + '\n    ') if withs else '', extra, vlname, vlname, N, dpred, N, (' * ' + ins_req) if ins_req else '',
                  N, vlname, (ins_ens + ' * ') if ins_ens else '', '', dpred, N, spec['fn'], ', '.join(args)))
        # tidy: Ensure with no input registers
        return txt, None, dict(n=N)
    if sh == 'tu':
        cell, pred, N = reg_info(dest['ctype'], vlen)
        return ('%s\n/*@ With (M : list Z) (Y : list Z)\n    Require qcp_a0 == qcp_a1 && 0 <= qcp_a3 && qcp_a3 <= %d &&\n'
                '            %s::undef_full(qcp_r->s, %d) * %s::full(qcp_a1->s, %d, M) * %s::full(qcp_a2->s, %d, Y)\n'
                '    Ensure %s::full(qcp_a1@pre->s, %d, M) * %s::full(qcp_a2@pre->s, %d, Y) *\n           %s::full(qcp_r@pre->s, %d, %s(qcp_a3@pre, M, Y)) */;\n'
                % (sig, N, pred, N, pred, N, pred, N, pred, N, pred, N, pred, N, spec['fn'])), None, {}
    if sh in ('red', 'fred'):
        cell, pred, N1 = reg_info(dest['ctype'], vlen)
        cell, pred8, N = reg_info(ps[1]['ctype'], vlen)
        if sh == 'red':
            return ('%s\n/*@ With (V : list Z) (B : list Z)\n    Require 0 < qcp_a2 && qcp_a2 <= %d &&\n'
                    '            %s::undef_full(qcp_r->s, %d) * %s::full(qcp_a0->s, %d, V) * %s::full(qcp_a1->s, %d, B)\n'
                    '    Ensure exists T, Zlength(T) == %d - 1 &&\n           %s::full(qcp_a0@pre->s, %d, V) * %s::full(qcp_a1@pre->s, %d, B) *\n'
                    '           %s::full(qcp_r@pre->s, %d, cons(%s(qcp_a2@pre, V, Znth(0, B, 0)), T)) */;\n'
                    % (sig, N, pred, N1, pred8, N, pred, N1, N1, pred8, N, pred, N1, pred, N1, spec['fn'])), None, {}
        # vfredmax: the vl operand is an AVL (the compiler emits vsetvli with it): vl = vsl_app(vf, AVL)
        return ('%s\n/*@ With (V : list Z) (B : list Z) (vf : Z -> Z)\n    Require 0 < qcp_a2 && vsl_ok(%d, vf) &&\n'
                '            %s::undef_full(qcp_r->s, %d) * %s::full(qcp_a0->s, %d, V) * %s::full(qcp_a1->s, %d, B)\n'
                '    Ensure exists T, Zlength(T) == %d - 1 &&\n           %s::full(qcp_a0@pre->s, %d, V) * %s::full(qcp_a1@pre->s, %d, B) *\n'
                '           %s::full(qcp_r@pre->s, %d, cons(%s(vsl_app(vf, qcp_a2@pre), V, Znth(0, B, 0)), T)) */;\n'
                % (sig, N, pred, N1, pred8, N, pred, N1, N1, pred8, N, pred, N1, pred, N1, spec['fn'])), None, {}
    if sh == 'xs':
        cell, pred, N1 = reg_info(ps[0]['ctype'], vlen)
        return ('%s\n/*@ With (B : list Z)\n    Require %s::full(qcp_a0->s, %d, B)\n'
                '    Ensure __return == %s(B) && %s::full(qcp_a0@pre->s, %d, B) */;\n' % (sig, pred, N1, spec['fn'], pred, N1)), None, {}
    if sh == 'fs':
        cell, pred, N1 = reg_info(ps[0]['ctype'], vlen)
        return ('%s\n/*@ With (B : list Z)\n    Require %s::full(qcp_a0->s, %d, B)\n'
                '    Ensure bits32(__return) == Znth(0, B, 0) && %s::full(qcp_a0@pre->s, %d, B) */;\n' % (sig, pred, N1, pred, N1)), None, {}
    if sh == 'load':
        cell, pred, N = reg_info(dest['ctype'], vlen)
        mp, sz, et = MEM[ps[1]['ctype']]
        al = '' if sz == 1 else ' && ((size_t)qcp_a0 - b) %% %d == 0' % sz
        idx = '((size_t)qcp_a0 - b)' + ('' if sz == 1 else ' / %d' % sz)
        idxp = '((size_t)qcp_a0@pre - b)' + ('' if sz == 1 else ' / %d' % sz)
        return ('%s\n/*@ With (b : Z) (n : Z) (L : list %s)\n    Require 0 <= qcp_a1 && qcp_a1 <= %d && b <= (size_t)qcp_a0%s &&\n'
                '            %s + qcp_a1 <= n && %s::full(b, n, L) * %s::undef_full(qcp_r->s, %d)\n'
                '    Ensure exists T, Zlength(T) == %d - qcp_a1@pre &&\n           %s::full(b, n, L) *\n'
                '           %s::full(qcp_r@pre->s, %d, app(%s(qcp_a1@pre, sublist(%s, n, L)), T)) */;\n'
                % (sig, et, N, al, idx, mp, pred, N, N, mp, pred, N, spec['fn'], idxp)), None, {}
    if sh == 'gather':
        cell, pred, N = reg_info(dest['ctype'], vlen)
        return ('%s\n/*@ With (b : Z) (n : Z) (TB : list Z) (X : list Z)\n    Require 0 <= qcp_a2 && qcp_a2 <= %d && b <= (size_t)qcp_a0 &&\n'
                '            ((size_t)qcp_a0 - b) + 256 <= n &&\n'
                '            UCharArray::full(b, n, TB) * %s::full(qcp_a1->s, %d, X) * %s::undef_full(qcp_r->s, %d)\n'
                '    Ensure exists T, Zlength(T) == %d - qcp_a2@pre &&\n           UCharArray::full(b, n, TB) * %s::full(qcp_a1@pre->s, %d, X) *\n'
                '           %s::full(qcp_r@pre->s, %d, app(rv_vluxei8_list(qcp_a2@pre, sublist((size_t)qcp_a0@pre - b, n, TB), X), T)) */;\n'
                % (sig, N, pred, N, pred, N, N, pred, N, pred, N)), None, {}
    if sh == 'lseg6':
        cell, pred, N6 = reg_info(dest['ctype'], vlen)
        N = N6 // 6
        mp, sz, et = MEM[ps[1]['ctype']]
        return ('%s\n/*@ With (b : Z) (n : Z) (L : list fp32)\n    Require 0 <= qcp_a1 && qcp_a1 <= %d && b <= (size_t)qcp_a0 && ((size_t)qcp_a0 - b) %% 4 == 0 &&\n'
                '            ((size_t)qcp_a0 - b) / 4 + 6 * qcp_a1 <= n && %s::full(b, n, L) * %s::undef_full(qcp_r->s, %d)\n'
                '    Ensure exists T, Zlength(T) == 6 * (%d - qcp_a1@pre) &&\n           %s::full(b, n, L) *\n'
                '           %s::full(qcp_r@pre->s, %d, rv_vlseg6_list(%d, qcp_a1@pre, sublist(((size_t)qcp_a0@pre - b) / 4, n, L), T)) */;\n'
                % (sig, N, mp, pred, N6, N, mp, pred, N6, N)), None, {}
    if sh == 'vget':
        cell, pred, N = reg_info(dest['ctype'], vlen)
        cell, pred6, N6 = reg_info(ps[1]['ctype'], vlen)
        return ('%s\n/*@ With (T : list Z)\n    Require 0 <= qcp_a1 && qcp_a1 < %d && %s::undef_full(qcp_r->s, %d) * %s::full(qcp_a0->s, %d, T)\n'
                '    Ensure %s::full(qcp_a0@pre->s, %d, T) * %s::full(qcp_r@pre->s, %d, rv_vget_list(%d, qcp_a1@pre, T)) */;\n'
                % (sig, N6 // N, pred, N, pred6, N6, pred6, N6, pred, N, N)), None, {}
    if sh == 'store':
        cell, pred, N = reg_info(ps[1]['ctype'], vlen)
        mp, sz, et = MEM[ps[0]['ctype']]
        return ('%s\n/*@ With (V : list Z)\n    Require 0 <= qcp_a2 && qcp_a2 <= %d &&\n'
                '            %s::undef_full(qcp_a0, qcp_a2) * %s::full(qcp_a1->s, %d, V)\n'
                '    Ensure %s::full(qcp_a0@pre, qcp_a2@pre, %s(qcp_a2@pre, V)) * %s::full(qcp_a1@pre->s, %d, V) */;\n'
                % (sig, N, mp, pred, N, mp, spec['fn'], pred, N)), None, {}
    raise ValueError(sh)


# ------------------------------------------------------------------------------------------------ driver
def header(vlen, sigs, order):
    out = []
    out.append('/* Vekto unified RVV intrinsic contract library, VLEN = %d.  GENERATED by lib/rvv/gen_rvv.py (do not edit); the\n'
               '   source of truth is gen_rvv.py + RvvModel.v.  Pointer form (rvv_ptr_lower): a register is a struct with one array\n'
               '   field s of unsigned same-width lanes (bit patterns); float lanes are bit patterns; masks are unsigned char lanes 0/1.\n'
               '   Every contract is bodyless and functional: written lane = named Coq function (RvvModel.v) of the input lanes;\n'
               '   the tail (lanes >= vl) is tail-agnostic = existentially quantified T.  Environment: frm = RNE; vsetvl: vl = vf(AVL),\n'
               '   vf any function with vsetvl_rel (RVV 1.0 section 6.3). */\n' % vlen)
    out.append('/*@ Import Coq Require Import VektoRvv.RvvModel */')
    ent = ['CharArray::full : Z -> Z -> list Z -> Assertion', 'CharArray::undef_full: Z -> Z -> Assertion',
           'UCharArray::full : Z -> Z -> list Z -> Assertion', 'UCharArray::undef_full: Z -> Z -> Assertion',
           'UShortArray::full : Z -> Z -> list Z -> Assertion', 'UShortArray::undef_full: Z -> Z -> Assertion',
           'UIntArray::full : Z -> Z -> list Z -> Assertion', 'UIntArray::undef_full: Z -> Z -> Assertion',
           'IntArray::full : Z -> Z -> list Z -> Assertion', 'IntArray::undef_full: Z -> Z -> Assertion',
           'FloatArray::full : Z -> Z -> list fp32 -> Assertion', 'FloatArray::undef_full: Z -> Z -> Assertion',
           'Znth: {A} -> Z -> list A -> A -> A', 'sublist: {A} -> Z -> Z -> list A -> list A', 'bits32 : fp32 -> Z',
           'rv_decode_ustride : Z -> Z', 'rv_stride_last : Z -> Z -> Z', 'rv_stride_width : Z -> Z -> Z', 'vsl_ok : Z -> (Z -> Z) -> Prop', 'vsl_app : (Z -> Z) -> Z -> Z'] + ['%s : %s' % (f, s_) for f, s_ in COQ_SIGS]
    out.append('/*@ Extern Coq ' + '\n               '.join('(%s)' % e for e in ent) + ' */')
    out.append('typedef unsigned long long size_t;\ntypedef signed char int8_t;\ntypedef unsigned char uint8_t;\ntypedef int int32_t;\ntypedef unsigned int uint32_t;\ntypedef unsigned short uint16_t;')
    # register typedefs actually used
    used = {}
    for nme in order:
        ret, _, ps = parse_sig(sigs[nme])
        for p in ps:
            if is_reg(p['ctype']):
                used[p['ctype']] = reg_info(p['ctype'], vlen)
    for t in sorted(used):
        cell, pred, N = used[t]
        out.append('typedef struct %s { %s s[%d]; } %s;' % (t, cell, N, t))
    out.append('')
    return out


COQ_SIGS = []   # filled in main()


def coq_sig_of(name, spec):
    sh = spec['shape']
    fn = spec.get('fn')
    if sh == 'map':
        ps = parse_sig(SIGS[name])[2]
        nm = {p['name']: p for p in ps}
        toks = []
        for t in spec['order']:
            if t in ('vl', 'N'):
                toks.append('Z')
            elif t[0] == 'a':
                p = nm['qcp_' + t]
                toks.append('list Z' if p['ptr'] else 'Z')
        # first token is vl (Z); 'N' + vl for rgather
        return fn, ' -> '.join(toks[:] + ['list Z'])
    if sh in ('tu', 'cmpself'):
        return fn, 'Z -> list Z -> list Z -> list Z'
    if sh in ('red', 'fred'):
        return fn, 'Z -> list Z -> Z -> Z'
    if sh == 'xs':
        return fn, 'list Z -> Z'
    if sh == 'load':
        ps = parse_sig(SIGS[name])[2]
        mp, sz, et = MEM[ps[1]['ctype']]
        return fn, 'Z -> list %s -> list Z' % et
    if sh == 'gather':
        return fn, 'Z -> list Z -> list Z -> list Z'
    if sh == 'store':
        ps = parse_sig(SIGS[name])[2]
        mp, sz, et = MEM[ps[0]['ctype']]
        return fn, 'Z -> list Z -> list %s' % et
    if sh == 'whole':
        return fn, 'list Z -> list Z'
    if sh == 'lseg6':
        return fn, 'Z -> Z -> list fp32 -> list Z -> list Z'
    if sh == 'sstore':
        return fn, 'Z -> Z -> Z -> list Z -> list Z -> list Z -> Prop'
    if sh == 'strided':
        return fn, 'Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z'
    if sh == 'vset':
        return fn, 'Z -> Z -> list Z -> list Z -> list Z'
    if sh == 'sseg':
        return fn, 'Z -> Z -> Z -> list Z -> list Z'
    if sh == 'undefined':
        return fn, 'list Z -> list Z'
    if sh == 'mu':
        return fn, 'Z -> list Z -> list Z -> list Z -> list Z'
    if sh == 'vget':
        return fn, 'Z -> Z -> list Z -> list Z'
    return None


SIGS = {}


def main():
    global SIGS, COQ_SIGS
    out = sys.argv[1]
    here = os.path.dirname(os.path.abspath(__file__))
    SIGS = load_sigs(os.path.join(here, '..', '..', 'inventory.json'))
    missing = [n for n in SIGS if n not in OPS and n != 'qcp_assert']
    extra = [n for n in OPS if n not in SIGS]
    assert not missing and not extra, (missing, extra)
    order = sorted(OPS)
    seen = {}
    for n in order:
        r = coq_sig_of(n, OPS[n])
        if r and r[0] not in seen:
            seen[r[0]] = r[1]
    COQ_SIGS[:] = sorted(seen.items())
    ops_json = {}
    for vlen in VLENS:
        lines = header(vlen, SIGS, order)
        for n in order:
            spec = OPS[n]
            ret, nm, ps = parse_sig(SIGS[n])
            txt, _, info = gen_contract(n, spec, ret, ps, vlen)
            lines.append(txt)
        # Optional multi-spec extension: old headers keep their implicit-call ABI.
        extras = ['''/* Optional sparse vsse32 specs. Include after the base header. */
/*@ Import Coq Require Import VektoRvv.RvvArray */
/*@ Extern Coq (rv_sparse_undef : Z -> Z -> Z -> Assertion)
               (rv_sparse_full : Z -> Z -> Z -> list Z -> Assertion)
               (rv_sparse_disjoint : Z -> Z -> Prop) */''']
        for n in ('qcp_p_vsse32_v_u32m2', 'qcp_p_vsse32_v_u32m2_ustride'):
            N = vlen // 16
            st = 'rv_decode_ustride(qcp_a1)' if n.endswith('_ustride') else 'qcp_a1'
            stpre = 'rv_decode_ustride(qcp_a1@pre)' if n.endswith('_ustride') else 'qcp_a1@pre'
            extras.append(SIGS[n] + f'''
/*@ sparse With (A : list Z)
    Require 0 <= qcp_a3 && qcp_a3 <= {N} && rv_sparse_disjoint(qcp_a3, {st}) &&
      rv_sparse_undef((size_t)qcp_a0, {st}, qcp_a3) * UIntArray::full(qcp_a2->s, {N}, A)
    Ensure rv_sparse_full((size_t)qcp_a0@pre, {stpre}, qcp_a3@pre, rv_vse_u32_list(qcp_a3@pre, A)) *
      UIntArray::full(qcp_a2@pre->s, {N}, A) */;
''')
        # QCP clears prior named specs if an unnamed declaration comes last.
        # A named alias gives explicit access to the unchanged window semantics.
        for n in ('qcp_p_vsse32_v_u32m2', 'qcp_p_vsse32_v_u32m2_ustride'):
            ret, nm, ps = parse_sig(SIGS[n])
            txt, _, info = gen_contract(n, OPS[n], ret, ps, vlen)
            extras.append(txt.replace('/*@ With', '/*@ window With', 1))
        open(os.path.join(out, 'rvv_sparse_contracts_vlen%d.h' % vlen), 'w').write('\n'.join(extras))
        lines.append('void qcp_assert(int c)\n/*@ Require c != 0 && emp\n    Ensure emp */;\n')
        open(os.path.join(out, 'rvv_contracts_vlen%d.h' % vlen), 'w').write('\n'.join(lines))
    for n in order:
        ret, nm, ps = parse_sig(SIGS[n])
        ops_json[n] = dict(spec=OPS[n], signature=SIGS[n])
    json.dump(dict(ops=ops_json, coq_sigs=COQ_SIGS), open(os.path.join(out, 'rvv_ops.json'), 'w'), indent=1)
    print('ops', len(OPS), 'coq functions', len(COQ_SIGS))


main()
