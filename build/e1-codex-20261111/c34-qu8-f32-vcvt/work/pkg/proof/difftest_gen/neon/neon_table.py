"""The one table from which the NEON library artefacts are generated:
   lib/neon/neon_contracts.h, lib/neon/neon_types.h (shim draft), lib/neon/NeonLibFacts.v,
   lib/neon/difftest/neon_dt.c, and the Coq difftest checkers.
Every intrinsic is described once here; nothing else lists intrinsics."""

# register types: key -> (C type, lanes, lane width, float lanes?)
RT = {
    'f32x4': ('float32x4_t', 4, 32, True),
    'f32x2': ('float32x2_t', 2, 32, True),
    's32x4': ('int32x4_t', 4, 32, False),
    'u32x4': ('uint32x4_t', 4, 32, False),
    's32x2': ('int32x2_t', 2, 32, False),
    'u16x8': ('uint16x8_t', 8, 16, False),
    'u32x2x2': ('uint32x2x2_t', 4, 32, False),
    'u32x2': ('uint32x2_t', 2, 32, False),
    's16x8': ('int16x8_t', 8, 16, False),
    's16x4': ('int16x4_t', 4, 16, False),
    'u16x4': ('uint16x4_t', 4, 16, False),
    's8x16': ('int8x16_t', 16, 8, False),
    'u8x16': ('uint8x16_t', 16, 8, False),
    's8x8': ('uint8x8_t', 8, 8, False),
    'u8x8': ('uuint8x8_t', 8, 8, False),
    'u8x64': ('uint8x16x4_t', 64, 8, False),   # four Q registers, flat (memory layout of the struct)
}
CELL = {8: ('UCharArray', 'unsigned char'), 16: ('UShortArray', 'unsigned short'), 32: ('UIntArray', 'unsigned int'), 64: ('UInt64Array', 'unsigned long long')}
# scalar types: key -> (C type, Coq type, kind)
ST = {
    'f32': ('float', 'fp32', 'float'),
    'u16': ('uint16_t', 'Z', 'int'),
    'u32': ('uint32_t', 'Z', 'int'), 'i32': ('int32_t', 'Z', 'int'), 'i16': ('int16_t', 'Z', 'int'), 'i8': ('uint8_t', 'Z', 'int'), 'u8': ('uint8_t', 'Z', 'int'),
}
# memory element types: key -> (C element type, QCP array module, QCP load/store element name, lane pattern read, bytes)
MT = {
    'f32': ('float', 'FloatArray', 'float', 'fp32', 4),
    's8': ('uint8_t', 'UCharArray', 'char', 'Z', 1),
    'u8': ('uint8_t', 'UCharArray', 'unsigned char', 'Z', 1),
    'u16': ('uint16_t', 'UShortArray', 'unsigned short', 'Z', 2),
    'i32': ('int32_t', 'IntArray', 'int', 'Z', 4),
    'u32': ('uint32_t', 'UIntArray', 'unsigned int', 'Z', 4),
}

OPS = []   # dicts


def op(name, kind, **kw):
    d = dict(name=name, kind=kind, coq=kw.pop('coq', 'n_' + name))
    d.update(kw)
    OPS.append(d)


def pure(name, ret, args, **kw):
    """register/scalar op: args are 'R:<rt>', 'S:<st>' or 'I:<lo>:<hi>' (immediate, inclusive)"""
    op(name, 'pure', ret=ret, args=args, **kw)


# ----------------------------------------------------------------------------------------------- floating point
for nm in ['vmulq_f32', 'vaddq_f32']:
    pure(nm, 'R:f32x4', ['R:f32x4', 'R:f32x4'], rel=True)
for nm in ['vsubq_f32', 'vdivq_f32', 'vmaxq_f32', 'vminq_f32']:
    pure(nm, 'R:f32x4', ['R:f32x4', 'R:f32x4'], swapcheck=True)
for nm in ['vabsq_f32', 'vnegq_f32', 'vsqrtq_f32']:
    pure(nm, 'R:f32x4', ['R:f32x4'])
for nm in ['vfmaq_f32', 'vfmsq_f32', 'vmlaq_f32', 'vmlsq_f32']:
    pure(nm, 'R:f32x4', ['R:f32x4', 'R:f32x4', 'R:f32x4'], rel=True, fpc_off=nm in ('vmlaq_f32', 'vmlsq_f32'))
pure('vdupq_n_f32', 'R:f32x4', ['S:f32'])
pure('vcvtq_f32_s32', 'R:f32x4', ['R:s32x4'])
pure('vcvtnq_s32_f32', 'R:s32x4', ['R:f32x4'])
pure('vmax_f32', 'R:f32x2', ['R:f32x2', 'R:f32x2'], swapcheck=True)
pure('vpmax_f32', 'R:f32x2', ['R:f32x2', 'R:f32x2'])
pure('vget_low_f32', 'R:f32x2', ['R:f32x4'])
pure('vget_high_f32', 'R:f32x2', ['R:f32x4'])
pure('vget_lane_f32', 'S:f32', ['R:f32x2', 'I:0:1'])
pure('vbslq_f32', 'R:f32x4', ['R:u32x4', 'R:f32x4', 'R:f32x4'])
pure('vreinterpretq_s32_f32', 'R:s32x4', ['R:f32x4'])
pure('vreinterpretq_f32_s32', 'R:f32x4', ['R:s32x4'])
pure('vreinterpretq_u32_f32', 'R:u32x4', ['R:f32x4'])
pure('vreinterpretq_f32_u32', 'R:f32x4', ['R:u32x4'])
# ----------------------------------------------------------------------------------------------- 32-bit integer
pure('vdupq_n_s32', 'R:s32x4', ['S:i32'])
pure('vmovq_n_s32', 'R:s32x4', ['S:i32'])
pure('vandq_s32', 'R:s32x4', ['R:s32x4', 'R:s32x4'])
pure('vorrq_s32', 'R:s32x4', ['R:s32x4', 'R:s32x4'])
pure('vcltq_s32', 'R:u32x4', ['R:s32x4', 'R:s32x4'])
pure('vmulq_s32', 'R:s32x4', ['R:s32x4', 'R:s32x4'])
pure('vmlaq_s32', 'R:s32x4', ['R:s32x4', 'R:s32x4', 'R:s32x4'])
pure('vrshlq_s32', 'R:s32x4', ['R:s32x4', 'R:s32x4'])
pure('vshlq_n_u32', 'R:u32x4', ['R:u32x4', 'I:0:31'])
pure('vqmovn_s32', 'R:s16x4', ['R:s32x4'])
pure('vmovl_s16', 'R:s32x4', ['R:s16x4'])
# ----------------------------------------------------------------------------------------------- 16-bit
pure('vdupq_n_s16', 'R:s16x8', ['S:i16'])
pure('vqaddq_s16', 'R:s16x8', ['R:s16x8', 'R:s16x8'])
pure('vcombine_s16', 'R:s16x8', ['R:s16x4', 'R:s16x4'])
pure('vget_low_s16', 'R:s16x4', ['R:s16x8'])
pure('vget_high_s16', 'R:s16x4', ['R:s16x8'])
pure('vqmovn_s16', 'R:s8x8', ['R:s16x8'])
pure('vaddw_s8', 'R:s16x8', ['R:s16x8', 'R:s8x8'])
pure('vsubl_s8', 'R:s16x8', ['R:s8x8', 'R:s8x8'])
# ----------------------------------------------------------------------------------------------- 8-bit
pure('vdupq_n_s8', 'R:s8x16', ['S:i8'])
pure('vdupq_n_u8', 'R:u8x16', ['S:u8'])
pure('vdup_n_s8', 'R:s8x8', ['S:i8'])
for s, t in (('s8', 's'), ('u8', 'u')):
    pure('vmaxq_' + s, 'R:%s8x16' % t, ['R:%s8x16' % t] * 2)
    pure('vminq_' + s, 'R:%s8x16' % t, ['R:%s8x16' % t] * 2)
    pure('vmax_' + s, 'R:%s8x8' % t, ['R:%s8x8' % t] * 2)
    pure('vmin_' + s, 'R:%s8x8' % t, ['R:%s8x8' % t] * 2)
    pure('vpmax_' + s, 'R:%s8x8' % t, ['R:%s8x8' % t] * 2)
    pure('vpmin_' + s, 'R:%s8x8' % t, ['R:%s8x8' % t] * 2)
    pure('vget_low_' + s, 'R:%s8x8' % t, ['R:%s8x16' % t])
    pure('vget_high_' + s, 'R:%s8x8' % t, ['R:%s8x16' % t])
    pure('vext_' + s, 'R:%s8x8' % t, ['R:%s8x8' % t, 'R:%s8x8' % t, 'I:0:7'])
pure('vget_lane_s8', 'S:i8', ['R:s8x8', 'I:0:7'])
pure('vget_lane_u8', 'S:u8', ['R:u8x8', 'I:0:7'])
pure('vcombine_s8', 'R:s8x16', ['R:s8x8', 'R:s8x8'])
pure('vqtbl4q_u8', 'R:u8x16', ['R:u8x64', 'R:u8x16'])
pure('vreinterpret_u16_s8', 'R:u16x4', ['R:s8x8'])
pure('vreinterpret_u32_s8', 'R:u32x2', ['R:s8x8'])
pure('vreinterpret_u16_u8', 'R:u16x4', ['R:u8x8'])
pure('vreinterpret_u32_u8', 'R:u32x2', ['R:u8x8'])

# ----------------------------------------------------------------------------------------------- v1.1 (E1 c01 requests)
pure('vshrq_n_s32', 'R:s32x4', ['R:s32x4', 'I:1:32'])
pure('vmlal_lane_s16', 'R:s32x4', ['R:s32x4', 'R:s16x4', 'R:s16x4', 'I:0:3'])
pure('vmovl_s8', 'R:s16x8', ['R:s8x8'])
pure('vshl_n_s8', 'R:s8x8', ['R:s8x8', 'I:0:7'])
pure('vand_s8', 'R:s8x8', ['R:s8x8', 'R:s8x8'])
# lit: C literal arguments (conversion of an int literal to uint8_t is part of the test: INT8_C(0xf0) -> -16)
pure('vmov_n_s8', 'R:s8x8', ['S:i8'], lit=['INT8_C(0xf0)', 'INT8_C(0x0f)', 'INT8_C(0x80)', 'INT8_C(0x7f)', '-128', '255'])
# E1 c03 / c04 / c07 requests (v1.1, second batch)
pure('vdupq_lane_f32', 'R:f32x4', ['R:f32x2', 'I:0:1'])
pure('vmovq_n_f32', 'R:f32x4', ['S:f32'])
pure('vfmaq_laneq_f32', 'R:f32x4', ['R:f32x4', 'R:f32x4', 'R:f32x4', 'I:0:3'], rel=True, noswap=True)
pure('vzip1q_f32', 'R:f32x4', ['R:f32x4', 'R:f32x4'])
pure('vzip2q_f32', 'R:f32x4', ['R:f32x4', 'R:f32x4'])
pure('vdupq_n_u32', 'R:u32x4', ['S:u32'])
pure('vaddq_u32', 'R:u32x4', ['R:u32x4', 'R:u32x4'])
pure('vcgtq_f32', 'R:u32x4', ['R:f32x4', 'R:f32x4'])
pure('vbslq_u32', 'R:u32x4', ['R:u32x4', 'R:u32x4', 'R:u32x4'])
pure('vget_low_u32', 'R:u32x2', ['R:u32x4'])
pure('vget_high_u32', 'R:u32x2', ['R:u32x4'])
# ----------------------------------------------------------------------------------------------- memory
# loads: window of N elements read from the array at index idx (general form: base + offset)
def load(name, ret, mt, N, dup=False, partial=False):
    op(name, 'load', ret='R:' + ret, mt=mt, N=N, dup=dup, partial=partial)
def ldlane(name, ret, mt, lanes):
    """load ONE element from memory into lane `lane` of a register operand (the other lanes are kept)"""
    op(name, 'ldlane', ret='R:' + ret, mt=mt, lanes=lanes)
def store(name, arg, mt, N, coq_out=None):
    op(name, 'store', args=['R:' + arg], mt=mt, N=N)
def lstore(name, arg, mt, nb, lanes, ctype, coq=None):
    """store of ONE lane (of an 8/16/32-bit lane type) into a byte (or float) array"""
    op(name, 'lstore', args=['R:' + arg], mt=mt, nb=nb, lanes=lanes, ctype=ctype, coq=coq or 'n_' + name)

load('vld1q_f32', 'f32x4', 'f32', 4, partial=True)
op('vld1q_f32_mix', 'ldpart', ret='R:f32x4', mt='f32', N=4, cname='vld1q_f32', coq='n_vld1q_f32_mix_rel')
load('vld1_f32', 'f32x2', 'f32', 2)
load('vld1q_dup_f32', 'f32x4', 'f32', 1, dup=True)
load('vld1_dup_f32', 'f32x2', 'f32', 1, dup=True)
load('vld1q_s8', 's8x16', 's8', 16)
load('vld1q_u8', 'u8x16', 'u8', 16)
load('vld1q_s32', 's32x4', 'i32', 4)
load('vld1q_dup_s32', 's32x4', 'i32', 1, dup=True)
load('vld1_u8', 's8x8', 's8', 8)
load('vld1_u8', 'u8x8', 'u8', 8)
store('vst1q_f32', 'f32x4', 'f32', 4)
ldlane('vld1q_lane_f32', 'f32x4', 'f32', 4)
load('vld1q_u32', 'u32x4', 'u32', 4, partial=True)
op('vld1q_u32_mix', 'ldpart', ret='R:u32x4', mt='u32', N=4, cname='vld1q_u32', coq='n_vld1q_u32_mix_rel')
store('vst1q_u32', 'u32x4', 'u32', 4)
store('vst1_u32', 'u32x2', 'u32', 2)
lstore('vst1q_lane_f32', 'f32x4', 'f32', 1, 4, 'float *')
store('vst1_f32', 'f32x2', 'f32', 2)
store('vst1q_s8', 's8x16', 's8', 16)
store('vst1q_u8', 'u8x16', 'u8', 16)
store('vst1_s8', 's8x8', 's8', 8)
store('vst1_u8', 'u8x8', 'u8', 8)
lstore('vst1_lane_f32', 'f32x2', 'f32', 1, 2, 'float *')
lstore('vst1_lane_s8', 's8x8', 's8', 1, 8, 'uint8_t *')
lstore('vst1_lane_u8', 'u8x8', 'u8', 1, 8, 'uint8_t *')
# lane stores of 16/32-bit lanes into byte buffers: unsigned-byte buffer (primary) and signed-char buffer (_sb)
lstore('vst1_lane_u16', 'u16x4', 'u8', 2, 4, 'uint16_t *')
lstore('vst1_lane_u32', 'u32x2', 'u8', 4, 2, 'uint32_t *')
lstore('vst1_lane_u16_sb', 'u16x4', 's8', 2, 4, 'uint16_t *')
lstore('vst1_lane_u32_sb', 'u32x2', 's8', 4, 2, 'uint32_t *')

# v1.6 E1 requests (deduplicated)
pure('vandq_u32', 'R:u32x4', ['R:u32x4', 'R:u32x4'])
pure('vextq_f32', 'R:f32x4', ['R:f32x4', 'R:f32x4', 'I:0:3'], alias=True)
pure('vfmaq_lane_f32', 'R:f32x4', ['R:f32x4', 'R:f32x4', 'R:f32x2', 'I:0:1'], rel=True, noswap=True)
pure('vmovq_n_s16', 'R:s16x8', ['S:i16'])
pure('vaddw_s16', 'R:s32x4', ['R:s32x4', 'R:s16x4'])
pure('vaddq_s32', 'R:s32x4', ['R:s32x4', 'R:s32x4'])
pure('vadd_s32', 'R:s32x2', ['R:s32x2', 'R:s32x2'])
pure('vadd_u32', 'R:u32x2', ['R:u32x2', 'R:u32x2'])
pure('vget_low_s32', 'R:s32x2', ['R:s32x4'])
pure('vextq_s32', 'R:s32x4', ['R:s32x4', 'R:s32x4', 'I:0:3'], alias=True)
pure('vextq_u32', 'R:u32x4', ['R:u32x4', 'R:u32x4', 'I:0:3'], alias=True)
pure('vgetq_lane_s32', 'S:i32', ['R:s32x4', 'I:0:3'])
pure('vgetq_lane_u32', 'S:u32', ['R:u32x4', 'I:0:3'])
pure('vaddw_u16', 'R:u32x4', ['R:u32x4', 'R:u16x4'])
pure('vaddw_u8', 'R:u16x8', ['R:u16x8', 'R:u8x8'])
pure('vget_low_u16', 'R:u16x4', ['R:u16x8'])
pure('vget_high_u16', 'R:u16x4', ['R:u16x8'])
pure('vmovq_n_u16', 'R:u16x8', ['S:u16'])
pure('vdupq_n_u16', 'R:u16x8', ['S:u16'])
pure('vmov_n_u32', 'R:u32x2', ['S:u32'])
pure('vdup_n_u32', 'R:u32x2', ['S:u32'])
pure('vzip_u32', 'R:u32x2x2', ['R:u32x2', 'R:u32x2'])
pure('vadd_u16', 'R:u16x4', ['R:u16x4', 'R:u16x4'])
pure('vand_u16', 'R:u16x4', ['R:u16x4', 'R:u16x4'])
pure('vorr_u16', 'R:u16x4', ['R:u16x4', 'R:u16x4'])
pure('vbsl_u16', 'R:u16x4', ['R:u16x4', 'R:u16x4', 'R:u16x4'])
pure('vaddq_u16', 'R:u16x8', ['R:u16x8', 'R:u16x8'])
pure('vandq_u16', 'R:u16x8', ['R:u16x8', 'R:u16x8'])
pure('vorrq_u16', 'R:u16x8', ['R:u16x8', 'R:u16x8'])
pure('vbslq_u16', 'R:u16x8', ['R:u16x8', 'R:u16x8', 'R:u16x8'])
pure('vcgtq_u32', 'R:u32x4', ['R:u32x4', 'R:u32x4'])
pure('vcombine_u16', 'R:u16x8', ['R:u16x4', 'R:u16x4'], alias=True)
pure('vext_u16', 'R:u16x4', ['R:u16x4', 'R:u16x4', 'I:0:3'], alias=True)
pure('vmaxq_u32', 'R:u32x4', ['R:u32x4', 'R:u32x4'])
pure('vmovn_u32', 'R:u16x4', ['R:u32x4'])
pure('vreinterpret_u32_u16', 'R:u32x2', ['R:u16x4'])
pure('vshrn_n_u32', 'R:u16x4', ['R:u32x4', 'I:1:16'])
pure('vdup_n_u8', 'R:u8x8', ['S:u8'])
pure('vsubl_u8', 'R:u16x8', ['R:u8x8', 'R:u8x8'])
pure('vreinterpretq_s16_u16', 'R:s16x8', ['R:u16x8'])
pure('vqmovun_s16', 'R:u8x8', ['R:s16x8'])
pure('vcaltq_f32', 'R:u32x4', ['R:f32x4', 'R:f32x4'])
pure('vmovq_n_u32', 'R:u32x4', ['S:u32'])
pure('vorrq_u32', 'R:u32x4', ['R:u32x4', 'R:u32x4'])
pure('vbslq_s16', 'R:s16x8', ['R:u16x8', 'R:s16x8', 'R:s16x8'])
pure('vcltq_s16', 'R:u16x8', ['R:s16x8', 'R:s16x8'])
pure('vqrdmulhq_s16', 'R:s16x8', ['R:s16x8', 'R:s16x8'])
pure('vshlq_n_s16', 'R:s16x8', ['R:s16x8', 'I:0:15'])
pure('vsubw_s8', 'R:s16x8', ['R:s16x8', 'R:s8x8'])
pure('vmull_s16', 'R:s32x4', ['R:s16x4', 'R:s16x4'])
pure('vqsubq_s32', 'R:s32x4', ['R:s32x4', 'R:s32x4'])
pure('vqmovn_high_s32', 'R:s16x8', ['R:s16x4', 'R:s32x4'])

load('vld1_s32', 's32x2', 'i32', 2)
load('vld1_u32', 'u32x2', 'u32', 2)
store('vst1_s32', 's32x2', 'i32', 2)
store('vst1q_s32', 's32x4', 'i32', 4)
store('vst1_u16', 'u16x4', 'u16', 4)
store('vst1q_u16', 'u16x8', 'u16', 8)
ldlane('vld1_lane_u32', 'u32x2', 'u32', 2)
ldlane('vld2_lane_u32', 'u32x2x2', 'u32', 2)

# v1.6.1: ACLE tuple component helpers (providers, not ISA instructions).
pure('tuple_get_uint32x2x2_t', 'R:u32x2', ['R:u32x2x2', 'I:0:1'], v161=True)
op('tuple_set_uint32x2x2_t', 'tupleset', coq='n_tuple_set_uint32x2x2_t', v161=True)

COPY_TYPES = ['s32x2', 'u16x8', 'u32x2x2', 'f32x4', 'f32x2', 's32x4', 'u32x4', 'u32x2', 's16x8', 's16x4', 'u16x4', 's8x16', 'u8x16', 's8x8', 'u8x8', 'u8x64']


def parse_t(s):
    p = s.split(':')
    return p
