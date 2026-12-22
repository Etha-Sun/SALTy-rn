#!/usr/bin/env python3
"""Differential test of the unified HVX library (HvxLib.HvxModel / HvxMem) against the real instructions under qemu-hexagon.

Every run: (1) generates the cases from a fixed seed, (2) builds hvx_dt.c with zig cc (clang 20) for each hardware configuration,
(3) runs the real instructions, (4) writes Coq data files (hex strings of the inputs and of the HARDWARE results) and checks them
with vm_compute against the named Coq functions, (5) writes difftest/summary.json.  Nothing is read from an earlier run.
Library functions covered: hvx_copy, hvx_vsplat, hvx_vand, hvx_vor, hvx_vror, hvx_vshuffW, hvx_loW, hvx_hiW, hvx_vlut32,
hvx_vlut32or, hvx_load_{u8,f32,i32}, hvx_store_{u8,f32,i32}, hvx_vstu_bytes, hvx_align_down (aligned-access masking).
usage: run_difftest.py --run-dir DIR --lib-coq-dir DIR_WITH_VO(HvxLib) --jobs 32 [--seed N]
"""
import argparse, concurrent.futures, hashlib, json, os, random, re, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[3] if False else None


def find_repo():
    p = HERE
    for _ in range(12):
        if (p / 'research/sol-pipeline-comparison-20261030/tools/ziglang/zig').exists():
            return p
        p = p.parent
    sys.exit('repository root not found')


REPO = find_repo()
TOOLS = REPO / 'research/sol-pipeline-comparison-20261030/tools'
ZIG = TOOLS / 'ziglang/zig'
XNN = REPO / 'benchmark/XNNPACK'
STUB = REPO / 'tools/rvv_ptr_lower/stub-include'
BUILD = REPO / 'build/e2e3-workers-20261106'
ENV_EXEC = REPO / '.local/qcp/env-exec.sh'
COQ_FLAGS_JSON = REPO / '.local/qcp/runtime/coq-flags.json'

# (label, qemu binary, -cpu, zig -mcpu)
HW = [
    ('qemu7.2-v67', TOOLS / 'qemu-hexagon-static', 'v67', 'hexagonv67+hvxv68+hvx_length128b'),
    ('qemu11.1.3-v68', TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-hexagon', 'v68', 'hexagonv68+hvxv68+hvx_length128b'),
    ('qemu11.1.3-v69', TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-hexagon', 'v69', 'hexagonv69+hvxv69+hvx_length128b'),
    ('qemu11.1.3-v71', TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-hexagon', 'v71', 'hexagonv71+hvxv71+hvx_length128b'),
    ('qemu11.1.3-v73', TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-hexagon', 'v73', 'hexagonv73+hvxv73+hvx_length128b'),
]

SPECIAL32 = [0x00000000, 0x80000000, 0x3F800000, 0xBF800000, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00000, 0x7F800001, 0xFF800001,
             0x7FA00000, 0x7FBFFFFF, 0x7FFFFFFF, 0xFFFFFFFF, 0x00000001, 0x80000001, 0x007FFFFF, 0x807FFFFF, 0x00800000, 0x7F7FFFFF,
             0xFF7FFFFF, 0x7FC00123, 0xFFC12345, 0x80000000, 0x7FFFFFFE, 0x12345678, 0xDEADBEEF, 0x000000FF, 0x0000FF00, 0x00FF0000, 0xFF000000]


def sh(cmd, log, cwd=None, timeout=7200, env=None):
    with open(log, 'w') as f:
        r = subprocess.run([str(c) for c in cmd], stdout=f, stderr=subprocess.STDOUT, cwd=cwd, timeout=timeout, env=env)
    return r.returncode


# --------------------------------------------------------------------------------------------------------------------
# case generation
# --------------------------------------------------------------------------------------------------------------------
class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.groups = {}      # group -> list of (c_line_without_op, meta)

    def vec(self, n=128, kind=None):
        r = self.r
        kind = kind or r.choice(['rand', 'rand', 'rand', 'ramp', 'zero', 'ones', 'alt'])
        if kind == 'rand':
            return bytes(r.getrandbits(8) for _ in range(n))
        if kind == 'ramp':
            s = r.randrange(256)
            return bytes((s + i) & 255 for i in range(n))
        if kind == 'zero':
            return bytes(n)
        if kind == 'ones':
            return bytes([255]) * n
        return bytes([0xAA, 0x55] * (n // 2))

    def words(self, nwords):
        r = self.r
        out = []
        for _ in range(nwords):
            out.append(r.choice(SPECIAL32) if r.random() < 0.5 else r.getrandbits(32))
        return b''.join(w.to_bytes(4, 'little') for w in out)

    def add(self, group, op, args, meta=None):
        self.groups.setdefault(group, []).append((op, args, meta or {}))


def hx(b):
    return b.hex()


def make_cases(seed):
    g = Gen(seed)
    r = g.r
    rts_small = list(range(-300, 301)) + [127, 128, 129, 255, 256, 1000, 2 ** 31 - 1, -2 ** 31, -2 ** 31 + 1, 0x12345678]
    # copy
    for _ in range(50):
        g.add('copy', 'COPY', [hx(g.vec())])
    for _ in range(50):
        g.add('copyp', 'COPYP', [hx(g.vec(256))])
    # splat
    ints = [0, 1, -1, 2, 127, 128, 255, 256, 32767, 32768, -32768, 65535, 65536, 0x7FFFFF, 0x800000, 0xFFFFFF, 0x1000000, 2 ** 31 - 1,
            -2 ** 31, 0x12345678, -0x12345678, -255, -256, -257]
    ints += [r.randrange(-2 ** 31, 2 ** 31) for _ in range(40)]
    for x in ints:
        g.add('splat', 'SPLAT', [str(x)], dict(rt=x))
    # and / or
    for op in ('AND', 'OR'):
        for _ in range(200):
            g.add(op.lower(), op, [hx(g.vec()), hx(g.vec())])
        for a in ('zero', 'ones'):
            for b in ('zero', 'ones', 'rand'):
                g.add(op.lower(), op, [hx(g.vec(kind=a)), hx(g.vec(kind=b))])
    # vror
    for rt in rts_small:
        g.add('ror', 'ROR', [str(rt), hx(g.vec())], dict(rt=rt))
    # vshuff
    shuff_rts = list(range(0, 128)) + [128, 129, 255, 256, 512, 1 << 20, -1, -2, -64, -128, -129, 0x7FFFFFFF, -2 ** 31]
    shuff_rts += [r.randrange(-2 ** 31, 2 ** 31) for _ in range(120)]
    for rt in shuff_rts:
        g.add('shuff', 'SHUFF', [str(rt), hx(g.vec()), hx(g.vec())], dict(rt=rt))
    # lo / hi
    for _ in range(100):
        g.add('lohi', 'LOHI', [hx(g.vec(256))])
    # vlut32 / vlut32or: Rt = every group 0..7 and many others; index vectors that hit every byte value
    lut_rts = list(range(0, 8)) * 4 + [8, 9, 10, 15, 16, 31, 63, 64, 127, 128, 255, 256, -1, -2, -8, 0x12345678, 0x7FFFFFFF, -2 ** 31]
    lut_rts += [r.randrange(-2 ** 31, 2 ** 31) for _ in range(40)]

    def idxvec(k):
        if k == 0:
            return bytes((i * 2) & 255 for i in range(128))
        if k == 1:
            return bytes((i * 2 + 1 + 128 * (i & 1)) & 255 for i in range(128))
        if k == 2:
            return bytes(range(128))
        if k == 3:
            return bytes(range(128, 256))
        return g.vec(kind='rand')
    for i, rt in enumerate(lut_rts):
        for k in (i % 4, 4):
            g.add('lut', 'LUT', [str(rt), hx(idxvec(k)), hx(g.vec(kind=r.choice(['rand', 'rand', 'ramp'])))], dict(rt=rt))
            g.add('lutor', 'LUTOR', [str(rt), hx(g.vec()), hx(idxvec(k)), hx(g.vec(kind=r.choice(['rand', 'rand', 'ramp'])))], dict(rt=rt))
    # loads: buffer of 384 bytes at a 128-aligned base; offsets are relative to the base
    def loadbuf(kind):
        return g.vec(384, 'rand') if kind == 'u8' else g.words(96)
    for off in range(0, 256):
        for _ in range(2):
            g.add('loadu_u8', 'LOADU', [str(off), hx(loadbuf('u8'))], dict(off=off))
    for off in range(0, 256, 4):
        for _ in range(2):
            g.add('loadu_f32', 'LOADU', [str(off), hx(loadbuf('w'))], dict(off=off))
            g.add('loadu_i32', 'LOADU', [str(off), hx(loadbuf('w'))], dict(off=off))
    for off in (0, 128, 256):
        for _ in range(4):
            g.add('loada_u8', 'LOADA', [str(off), hx(loadbuf('u8'))], dict(off=off))
            g.add('loada_f32', 'LOADA', [str(off), hx(loadbuf('w'))], dict(off=off))
            g.add('loada_i32', 'LOADA', [str(off), hx(loadbuf('w'))], dict(off=off))
    for off in range(0, 256):          # aligned-type access at ANY address: hardware masks the low 7 bits
        g.add('loada_mask', 'LOADA', [str(off), hx(loadbuf('u8'))], dict(off=off))
    # stores
    for off in range(0, 256):
        for kind in ('rand', 'zero'):
            g.add('storeu_u8', 'STOREU', [str(off), hx(g.vec(kind=kind))], dict(off=off))
    for off in range(0, 256, 4):
        g.add('storeu_f32', 'STOREU', [str(off), hx(g.words(32))], dict(off=off))
        g.add('storeu_i32', 'STOREU', [str(off), hx(g.words(32))], dict(off=off))
    for off in (0, 128, 256):
        for _ in range(4):
            g.add('storea_u8', 'STOREA', [str(off), hx(g.vec())], dict(off=off))
            g.add('storea_f32', 'STOREA', [str(off), hx(g.words(32))], dict(off=off))
            g.add('storea_i32', 'STOREA', [str(off), hx(g.words(32))], dict(off=off))
    for off in range(0, 256):
        g.add('storea_mask', 'STOREA', [str(off), hx(g.vec())], dict(off=off))
    # vstu_variable: all n at 16 offsets; all offsets 0..127 at 10 lengths; random in the 384-byte region
    offs16 = [0, 1, 2, 3, 7, 8, 31, 32, 63, 64, 65, 96, 100, 120, 126, 127]
    for off in offs16:
        for n in range(1, 129):
            g.add('vstu', 'VSTU', [str(off), str(n), hx(g.vec())], dict(off=off, n=n))
    for off in range(0, 128):
        for n in (1, 2, 3, 4, 63, 64, 65, 127, 128):
            g.add('vstu', 'VSTU', [str(off), str(n), hx(g.vec())], dict(off=off, n=n))
    for _ in range(200):
        g.add('vstu', 'VSTU', [str(r.randrange(0, 256)), str(r.randrange(1, 129)), hx(g.vec())], {})
    # n = 0 (outside the contract: Require 1 <= n): documented behaviour of the XNNPACK polyfill, see HVX-REPORT
    for off in range(0, 256):
        g.add('vstu_n0', 'VSTU', [str(off), '0', hx(g.vec())], dict(off=off, n=0))
    make_cases_v170(g)
    return g


# --------------------------------------------------------------------------------------------------------------------
# v1.7.0 additions (W33 H1/H2, W35 section C, W36 section C).  Appended after the v1.6.6 cases so that the random stream of the
# old groups is unchanged.
# --------------------------------------------------------------------------------------------------------------------
V170_GROUPS = {'vmaxb', 'vminb', 'vmaxub', 'vminub', 'splatb', 'loadu_s8', 'loada_s8', 'loadu_u16', 'loadu_u64', 'storeu_s8', 'storeu_u16', 'storeu_u64',
               'storeu_u32', 'vstu_w', 'loadu_mix_u8', 'loadu_mix_s8', 'loada_mix_u8', 'loada_mix_s8', 'loadu_mix_holes_u8', 'loadu_mix_holes_s8'}
MIX_OFFS = [0, 1, 2, 3, 5, 7, 8, 15, 16, 31, 32, 63, 64, 65, 100, 127, 128, 129, 200, 255]
MIX_CS = [1, 2, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33, 63, 64, 65, 96, 100, 126, 127]
VSTUW_OFFS = [0, 1, 2, 3, 7, 8, 15, 16, 17, 24, 31, 32, 33, 48, 63, 64]     # word offsets from the 128-byte aligned word 32 of the buffer


def make_cases_v170(g):
    r = g.r
    # ---- byte-lane max / min: all 65536 ordered byte pairs (512 vectors of 128 lanes) + random + extremes
    def pairvec(c):
        return (bytes(((c * 128 + i) >> 8) & 255 for i in range(128)), bytes((c * 128 + i) & 255 for i in range(128)))
    for op, grp in (('VMAXB', 'vmaxb'), ('VMINB', 'vminb'), ('VMAXUB', 'vmaxub'), ('VMINUB', 'vminub')):
        for c in range(512):
            a, b = pairvec(c)
            g.add(grp, op, [hx(a), hx(b)])
        for _ in range(100):
            g.add(grp, op, [hx(g.vec()), hx(g.vec())])
        for a in ('zero', 'ones', 'alt'):
            for b in ('zero', 'ones', 'alt', 'ramp'):
                g.add(grp, op, [hx(g.vec(kind=a)), hx(g.vec(kind=b))])
    # ---- Q6_Vb_vsplat_R: every byte value as Rt, negative values, values with garbage above the low byte, extremes, random
    rts = list(range(0, 256)) + list(range(-256, 0)) + [256, 257, 511, 512, 0x1234AB, 0x12345678, -0x12345678, 0x7FFFFF80, 2 ** 31 - 1, -2 ** 31,
                                                         -2 ** 31 + 1, 0xFFFF00, 0x7F7F7F7F, -0x7F7F7F7F, 0x80808080 - 2 ** 32]
    rts += [r.randrange(-2 ** 31, 2 ** 31) for _ in range(40)]
    for x in rts:
        g.add('splatb', 'SPLATB', [str(x)], dict(rt=x))

    def ramp384():
        s = r.randrange(256)
        return bytes((s + i) & 255 for i in range(384))
    # ---- typed-pointer UVector loads / stores at every byte offset 0..255 (byte memory for uint16_t / uint64_t, int8_t cells for s8)
    for grp, op in (('loadu_s8', 'LOADU_S8'), ('loadu_u16', 'LOADU_U16'), ('loadu_u64', 'LOADU_U64')):
        for off in range(0, 256):
            g.add(grp, op, [str(off), hx(g.vec(384, 'rand') if off % 8 else ramp384())], dict(off=off))
    for off in (0, 128, 256):
        for k in range(4):
            g.add('loada_s8', 'LOADA_S8', [str(off), hx(g.vec(384, 'rand') if k else ramp384())], dict(off=off))
    for grp, op in (('storeu_s8', 'STOREU_S8'), ('storeu_u16', 'STOREU_U16'), ('storeu_u64', 'STOREU_U64')):
        for off in range(0, 256):
            for kind in ('rand', 'zero'):
                g.add(grp, op, [str(off), hx(g.vec(kind=kind))], dict(off=off))
    # ---- H1: full store through uint32_t * at every word offset 0..63 of a genuine uint32_t buffer
    for offw in range(0, 64):
        for _ in range(2):
            g.add('storeu_u32', 'STOREU_W', [str(offw), hx(g.words(32))], dict(offw=offw))
    # ---- H2: the ORIGINAL polyfill vstu_variable into a uint32_t array: n = 4, 8, ..., 124 at 16 word offsets, two vectors each
    for offw in VSTUW_OFFS:
        for n in range(4, 125, 4):
            for _ in range(2):
                g.add('vstu_w', 'VSTU_W', [str(offw), str(n), hx(g.vec())], dict(offw=offw, n=n))

    # ---- partially initialised windows (mixed_full).  The harness executes the plain load; the Coq side states the window as a list
    # (option Z) built from the definedness mask ('1' = defined) and checks hvx_ld_mix_rel on the HARDWARE register.  Undefined cells hold
    # random garbage that differs between the two variants of every case.
    def mixcase(group, op, off, mask):
        buf = bytearray(g.vec(384, 'rand'))
        for j in range(384):
            if mask[j] == '0':
                buf[j] = r.getrandbits(8)            # garbage in the undefined cells
        g.add(group, op, [str(off), hx(bytes(buf)), mask], dict(off=off))
    for (gu, opu, ga, opa, tag) in (('loadu_mix_u8', 'LOADU', 'loada_mix_u8', 'LOADA', 'u8'), ('loadu_mix_s8', 'LOADU_S8', 'loada_mix_s8', 'LOADA_S8', 's8')):
        for off in MIX_OFFS:
            for c in MIX_CS:
                if off + c > 384:
                    continue
                mask = '1' * (off + c) + '0' * (384 - off - c)
                for _ in range(2):
                    mixcase(gu, opu, off, mask)
        for off in (0, 128, 256):
            for c in range(1, 128):
                mask = '1' * (off + c) + '0' * (384 - off - c)
                for _ in range(2):
                    mixcase(ga, opa, off, mask)
        for _ in range(300):                              # arbitrary holes; lane 0 always defined
            off = r.randrange(0, 256)
            d = r.choice([0.1, 0.5, 0.9])
            mask = ''.join('1' if r.random() < d else '0' for _ in range(384))
            mask = mask[:off] + '1' + mask[off + 1:]
            mixcase(gu.replace('mix_', 'mix_holes_'), opu, off, mask)


# --------------------------------------------------------------------------------------------------------------------
# Coq side
# --------------------------------------------------------------------------------------------------------------------
def q(s):
    return '"%s"' % s


def zl(x):
    return '(%d)' % x


GROUP_COQ = {
    # group: (tuple type, row builder (case, hwout) -> tuple text, checker body over t)
    'copy': ('string * string', lambda c, o: '(%s, %s)' % (q(c[0]), q(o[0])),
             'lbeq (hvx_copy (hex2bytes (fst t))) (hex2bytes (snd t))'),
    'copyp': ('string * string', lambda c, o: '(%s, %s)' % (q(c[0]), q(o[0])),
              'lbeq (hvx_copy (hex2bytes (fst t))) (hex2bytes (snd t))'),
    'splat': ('Z * string', lambda c, o: '(%s, %s)' % (zl(int(c[0])), q(o[0])),
              'lbeq (hvx_vsplat (fst t)) (hex2bytes (snd t))'),
    'and': ('string * string * string', lambda c, o: '(%s, %s, %s)' % (q(c[0]), q(c[1]), q(o[0])),
            'let a := fst (fst t) in let b := snd (fst t) in lbeq (hvx_vand (hex2bytes a) (hex2bytes b)) (hex2bytes (snd t))'),
    'or': ('string * string * string', lambda c, o: '(%s, %s, %s)' % (q(c[0]), q(c[1]), q(o[0])),
           'let a := fst (fst t) in let b := snd (fst t) in lbeq (hvx_vor (hex2bytes a) (hex2bytes b)) (hex2bytes (snd t))'),
    'ror': ('Z * string * string', lambda c, o: '(%s, %s, %s)' % (zl(int(c[0])), q(c[1]), q(o[0])),
            'let rt := fst (fst t) in let a := snd (fst t) in lbeq (hvx_vror (hex2bytes a) rt) (hex2bytes (snd t))'),
    'shuff': ('Z * string * string * string', lambda c, o: '(%s, %s, %s, %s)' % (zl(int(c[0])), q(c[1]), q(c[2]), q(o[0])),
              'match t with (rt, u, v, out) => lbeq (hvx_vshuffW (hex2bytes u) (hex2bytes v) rt) (hex2bytes out) end'),
    'lohi': ('string * string', lambda c, o: '(%s, %s)' % (q(c[0]), q(o[0])),
             'let w := hex2bytes (fst t) in lbeq (hvx_loW w ++ hvx_hiW w) (hex2bytes (snd t))'),
    'lut': ('Z * string * string * string', lambda c, o: '(%s, %s, %s, %s)' % (zl(int(c[0])), q(c[1]), q(c[2]), q(o[0])),
            'match t with (rt, u, v, out) => lbeq (hvx_vlut32 (hex2bytes u) (hex2bytes v) rt) (hex2bytes out) end'),
    'lutor': ('Z * string * string * string * string',
              lambda c, o: '(%s, %s, %s, %s, %s)' % (zl(int(c[0])), q(c[1]), q(c[2]), q(c[3]), q(o[0])),
              'match t with (rt, x, u, v, out) => lbeq (hvx_vlut32or (hex2bytes x) (hex2bytes u) (hex2bytes v) rt) (hex2bytes out) end'),
}


def load_row(c, o):          # c = [off, buf], o = [align, out]
    return '(%s, %s, %s, %s)' % (zl(int(c[0])), zl(int(o[0])), q(c[1]), q(o[1]))


def store_row(c, o):         # c = [off, v] ; o = [align, buf]
    return '(%s, %s, %s, %s)' % (zl(int(c[0])), zl(int(o[0])), q(c[1]), q(o[1]))


LOAD_T = 'Z * Z * string * string'
for name, model in (('loadu_u8', 'hvx_load_u8 (hex2bytes b) off'),
                    ('loadu_f32', 'hvx_load_f32 (buf_f32 (hex2bytes b)) (off / 4)'),
                    ('loadu_i32', 'hvx_load_i32 (buf_i32 (hex2bytes b)) (off / 4)'),
                    ('loada_u8', 'hvx_load_u8 (hex2bytes b) off'),
                    ('loada_f32', 'hvx_load_f32 (buf_f32 (hex2bytes b)) (off / 4)'),
                    ('loada_i32', 'hvx_load_i32 (buf_i32 (hex2bytes b)) (off / 4)'),
                    ('loada_mask', 'hvx_load_u8 (hex2bytes b) (hvx_align_down off)')):
    # the reported low 7 bits of the effective address must be off mod 128 (the buffer base is 128-aligned)
    GROUP_COQ[name] = (LOAD_T, load_row,
                       'match t with (off, al, b, out) => Z.eqb al (off mod 128) && lbeq (%s) (hex2bytes out) end' % model)

STORE_T = 'Z * Z * string * string'
for name, model in (('storeu_u8', 'hvx_store_u8 (hex2bytes v)'),
                    ('storeu_f32', 'bytes_of_f32 (hvx_store_f32 (hex2bytes v))'),
                    ('storeu_i32', 'bytes_of_i32 (hvx_store_i32 (hex2bytes v))'),
                    ('storea_u8', 'hvx_store_u8 (hex2bytes v)'),
                    ('storea_f32', 'bytes_of_f32 (hvx_store_f32 (hex2bytes v))'),
                    ('storea_i32', 'bytes_of_i32 (hvx_store_i32 (hex2bytes v))')):
    GROUP_COQ[name] = (STORE_T, store_row,
                       'match t with (off, al, v, out) => Z.eqb al (off mod 128) && lbeq (put (sentinel 384) off (%s)) (hex2bytes out) end' % model)
GROUP_COQ['storea_mask'] = (STORE_T, store_row,
                            'match t with (off, al, v, out) => Z.eqb al (off mod 128) && lbeq (put (sentinel 384) (hvx_align_down off) (hvx_store_u8 (hex2bytes v))) (hex2bytes out) end')
GROUP_COQ['vstu_n0'] = ('Z * Z * Z * string * string',
                        lambda c, o: '(%s, %s, %s, %s, %s)' % (zl(int(c[0])), zl(int(c[1])), zl(int(o[0])), q(c[2]), q(o[1])),
                        'match t with (off, n, al, v, out) => Z.eqb al (off mod 128) && lbeq (put (sentinel 384) off (vstu0_effect off (hex2bytes v))) (hex2bytes out) end')
GROUP_COQ['vstu'] = ('Z * Z * Z * string * string',
                     lambda c, o: '(%s, %s, %s, %s, %s)' % (zl(int(c[0])), zl(int(c[1])), zl(int(o[0])), q(c[2]), q(o[1])),
                     'match t with (off, n, al, v, out) => Z.eqb al (off mod 128) && lbeq (put (sentinel 384) off (hvx_vstu_bytes n (hex2bytes v))) (hex2bytes out) end')

# ---- v1.7.0 groups
for grp, fn in (('vmaxb', 'hvx_vmaxb'), ('vminb', 'hvx_vminb'), ('vmaxub', 'hvx_vmaxub'), ('vminub', 'hvx_vminub')):
    GROUP_COQ[grp] = ('string * string * string', lambda c, o: '(%s, %s, %s)' % (q(c[0]), q(c[1]), q(o[0])),
                      'let a := fst (fst t) in let b := snd (fst t) in lbeq (%s (hex2bytes a) (hex2bytes b)) (hex2bytes (snd t))' % fn)
GROUP_COQ['splatb'] = ('Z * string', lambda c, o: '(%s, %s)' % (zl(int(c[0])), q(o[0])),
                       'lbeq (hvx_vsplatb (fst t)) (hex2bytes (snd t))')
for name, model in (('loadu_s8', 'hvx_load_s8 (map hvx_s8 (hex2bytes b)) off'), ('loada_s8', 'hvx_load_s8 (map hvx_s8 (hex2bytes b)) off'),
                    ('loadu_u16', 'hvx_load_u8 (hex2bytes b) off'), ('loadu_u64', 'hvx_load_u8 (hex2bytes b) off')):
    GROUP_COQ[name] = (LOAD_T, load_row,
                       'match t with (off, al, b, out) => Z.eqb al (off mod 128) && lbeq (%s) (hex2bytes out) end' % model)
for name, model in (('storeu_s8', 'map (fun z => z mod 256) (hvx_store_s8 (hex2bytes v))'), ('storeu_u16', 'hvx_store_u8 (hex2bytes v)'),
                    ('storeu_u64', 'hvx_store_u8 (hex2bytes v)')):
    GROUP_COQ[name] = (STORE_T, store_row,
                       'match t with (off, al, v, out) => Z.eqb al (off mod 128) && lbeq (put (sentinel 384) off (%s)) (hex2bytes out) end' % model)
# word-view groups: the hardware buffer is 96 genuine uint32_t words (sentinel 0xA5A5A5A5), the data position is word 32 + offw
GROUP_COQ['storeu_u32'] = ('Z * Z * string * string', store_row,
                           'match t with (offw, al, v, out) => Z.eqb al ((4 * offw) mod 128) && lbeq (put (sentinelw 192) (32 + offw) (hvx_store_u32 (hex2bytes v))) (hex2words out) end')
GROUP_COQ['vstu_w'] = ('Z * Z * Z * string * string',
                       lambda c, o: '(%s, %s, %s, %s, %s)' % (zl(int(c[0])), zl(int(c[1])), zl(int(o[0])), q(c[2]), q(o[1])),
                       'match t with (offw, n, al, v, out) => Z.eqb al ((4 * offw) mod 128) && lbeq (put (sentinelw 192) (32 + offw) (hvx_vstu_words n (hex2bytes v))) (hex2words out) end')
# mixed windows: (off, aligned-address bits, buffer, definedness mask, hardware register)
def mix_row(c, o):
    return '(%s, %s, %s, %s, %s)' % (zl(int(c[0])), zl(int(o[0])), q(c[1]), q(c[2]), q(o[1]))


for name, sg in (('loadu_mix_u8', 'false'), ('loadu_mix_s8', 'true'), ('loada_mix_u8', 'false'), ('loada_mix_s8', 'true'),
                 ('loadu_mix_holes_u8', 'false'), ('loadu_mix_holes_s8', 'true')):
    GROUP_COQ[name] = ('Z * Z * string * string * string', mix_row,
                       'match t with (off, al, b, m, out) => Z.eqb al (off mod 128) && hvx_ld_mix_relb off (mask2S (hex2bytes b) m %s) (hex2bytes out) end' % sg)

COQ_HEAD = '''From Coq Require Import ZArith List String.
From HvxLib Require Import HvxModel HvxMem HvxExt.
From DiffT Require Import DiffUtil DiffUtilExt.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
'''


def emit_group(name, rows, ttype, chk):
    body = ';\n'.join(rows)
    return (COQ_HEAD + 'Definition data : list (%s) :=\n[\n%s\n].\n' % (ttype, body) +
            'Definition chk (t : %s) : bool := %s.\n' % (ttype, chk) +
            'Lemma ok_%s : forallb chk data = true.\nProof. vm_compute. reflexivity. Qed.\n' % name +
            'Definition count_%s : nat := List.length data.\nPrint Assumptions ok_%s.\n' % (name, name))


# --------------------------------------------------------------------------------------------------------------------
def build_and_run(work, label, qemu, cpu, mcpu, cases_file, env):
    exe = work / ('hvx_dt_' + label)
    rc = sh([ZIG, 'cc', '-target', 'hexagon-linux-musl', '-mcpu=' + mcpu, '-O1', '-static', '-I', XNN, '-I', XNN / 'src', '-I', STUB,
             HERE / 'hvx_dt.c', '-o', exe], work / ('build_%s.log' % label), env=env, timeout=1800)
    if rc:
        return dict(label=label, status='build-failed', rc=rc)
    out = work / ('hw_%s.txt' % label)
    with open(out, 'w') as f, open(work / ('run_%s.log' % label), 'w') as e:
        r = subprocess.run([str(qemu), '-cpu', cpu, str(exe), str(cases_file)], stdout=f, stderr=e, timeout=3600)
    return dict(label=label, status='ok' if r.returncode == 0 else 'run-failed', rc=r.returncode, out=str(out),
                sha256=hashlib.sha256(out.read_bytes()).hexdigest())


def coqc(flags, file, log, cwd, timeout=7200):
    cmd = ['prlimit', '--as=34359738368', 'timeout', str(timeout), ENV_EXEC] + flags[1:] + [str(file)]
    return sh(cmd, log, cwd=cwd, timeout=timeout + 60)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--run-dir', required=True)
    ap.add_argument('--lib-coq-dir', required=True, help='directory holding the compiled HvxLib .vo files (logical path HvxLib)')
    ap.add_argument('--jobs', type=int, default=32)
    ap.add_argument('--seed', type=int, default=20261110)
    ap.add_argument('--hw', default='all', help='comma list of hardware labels, or all')
    ap.add_argument('--dev-reuse-hw', default=None, help='DEVELOPMENT ONLY (never used by check_hvx.py): reuse hw_*.txt of an earlier difftest dir if its cases.txt is identical')
    a = ap.parse_args()
    run = Path(a.run_dir).resolve()
    work = run / 'difftest'
    work.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(work / 'zigcache'), ZIG_LOCAL_CACHE_DIR=str(work / 'zigcache-l'))
    g = make_cases(a.seed)
    # flatten in a fixed order and write the case file
    order = list(g.groups)
    flat = []
    for grp in order:
        for (op, args, meta) in g.groups[grp]:
            flat.append((grp, op, args))
    cases_file = work / 'cases.txt'
    cases_file.write_text('ARCH\n' + '\n'.join(' '.join([op] + args) for _, op, args in flat) + '\n')
    hws = [h for h in HW if a.hw == 'all' or h[0] in a.hw.split(',')]
    if a.dev_reuse_hw:
        old = Path(a.dev_reuse_hw)
        assert (old / 'cases.txt').read_text() == cases_file.read_text(), 'cases differ: cannot reuse'
        results = []
        for h in hws:
            o = work / ('hw_%s.txt' % h[0])
            o.write_text((old / ('hw_%s.txt' % h[0])).read_text())
            results.append(dict(label=h[0], status='ok', rc=0, out=str(o), sha256=hashlib.sha256(o.read_bytes()).hexdigest()))
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=min(a.jobs, len(hws))) as ex:
            results = list(ex.map(lambda h: build_and_run(work, h[0], h[1], h[2], h[3], cases_file, env), hws))
    summary = dict(seed=a.seed, cases=len(flat), hardware=[], groups={})
    primary = results[0]
    if primary['status'] != 'ok':
        summary['error'] = 'primary hardware configuration failed: %s' % primary
        (work / 'summary.json').write_text(json.dumps(summary, indent=1))
        sys.exit(1)
    lines0 = Path(primary['out']).read_text().split('\n')
    assert lines0[0].startswith('ARCH'), lines0[0]
    summary['arch_line_primary'] = lines0[0]
    hw0 = [l for l in lines0[1:] if l]
    assert len(hw0) == len(flat), (len(hw0), len(flat))
    # compare every other configuration byte for byte with the primary (all of them are real-instruction results)
    for res in results:
        entry = dict(label=res['label'], status=res['status'])
        if res['status'] == 'ok':
            ls = [l for l in Path(res['out']).read_text().split('\n')[1:] if l]
            diff = [i for i, (x, y) in enumerate(zip(ls, hw0)) if x != y]
            entry['identical_to_primary'] = (len(ls) == len(hw0) and not diff)
            entry['n_differing_cases'] = len(diff) + abs(len(ls) - len(hw0))
            entry['arch_line'] = Path(res['out']).read_text().split('\n')[0]
            if diff:
                entry['first_differing_cases'] = [dict(index=i, op=flat[i][1], group=flat[i][0], args=[x[:80] for x in flat[i][2]]) for i in diff[:5]]
        else:
            entry['rc'] = res.get('rc')
        summary['hardware'].append(entry)
    # Coq data from the PRIMARY hardware results
    cdir = work / 'coq'
    cdir.mkdir(exist_ok=True)
    (cdir / 'DiffUtil.v').write_text((HERE / 'DiffUtil.v').read_text())
    flags = json.loads(COQ_FLAGS_JSON.read_text())['flags']
    base = flags + ['-Q', str(Path(a.lib_coq_dir).resolve()), 'HvxLib', '-Q', str(cdir), 'DiffT']
    rc = coqc(base, cdir / 'DiffUtil.v', work / 'coq_DiffUtil.log', cdir)
    (cdir / 'DiffUtilExt.v').write_text((HERE / 'DiffUtilExt.v').read_text())
    rc = rc or coqc(base, cdir / 'DiffUtilExt.v', work / 'coq_DiffUtilExt.log', cdir)
    if rc:
        summary['error'] = 'DiffUtil.v / DiffUtilExt.v failed'
        (work / 'summary.json').write_text(json.dumps(summary, indent=1))
        sys.exit(1)
    idx = 0
    per = {}
    for grp in order:
        rows = []
        ttype, rowf, chk = GROUP_COQ[grp]
        for (op, args, meta) in g.groups[grp]:
            toks = hw0[idx].split()
            assert toks[0] == op, (toks[0], op)
            rows.append(rowf(args, toks[1:]))
            idx += 1
        per[grp] = len(rows)
        (cdir / ('Diff_%s.v' % grp)).write_text(emit_group(grp, rows, ttype, chk))
    summary['groups'] = per

    def run_one(grp):
        t0 = time.time()
        rc = coqc(base, cdir / ('Diff_%s.v' % grp), work / ('coq_%s.log' % grp), cdir)
        return grp, rc, round(time.time() - t0, 1)
    fails = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        for grp, rc, secs in ex.map(run_one, order):
            summary.setdefault('coq', {})[grp] = dict(rc=rc, seconds=secs, cases=per[grp])
            if rc:
                fails.append(grp)
    # the log of a passing group lists its assumptions; none may appear
    bad = []
    allowed = []
    al = BUILD / 'assumptions-allowlist.STANDARD.txt'
    for l in al.read_text().splitlines():
        l = l.strip()
        if l and not l.startswith('#'):
            allowed.append(l.split()[0])
    used_axioms = {}
    for grp in order:
        t = (work / ('coq_%s.log' % grp)).read_text()
        names = []
        for l in t.splitlines():
            mm = re.match(r'^(\S+)\s*:', l)
            if mm and not l.startswith(' '):
                names.append(mm.group(1))
        if 'Axioms:' not in t and 'Closed under the global context' not in t:
            bad.append((grp, 'no Print Assumptions output'))
        for nme in names:
            if nme.startswith('ok_') or nme == 'Axioms':
                continue
            if 'addr_of_arrow_field_inv' in nme or not any(nme == x or nme.endswith('.' + x) for x in allowed):
                bad.append((grp, nme))
            used_axioms.setdefault(nme, []).append(grp)
    summary['axioms_used_by_groups'] = used_axioms
    summary['groups_with_disallowed_axioms'] = bad
    summary['failed_groups'] = fails
    # negative control (v1.7.0 groups): flip one hex digit of the FIRST hardware datum (its first lane/byte/word, which every checker
    # constrains) and require that Coq REJECTS the file

    def neg_one(grp):
        txt = (cdir / ('Diff_%s.v' % grp)).read_text()
        i = txt.index('Definition data')
        j = txt.index('[\n', i) + 2
        k = txt.index('\n', j)
        row = txt[j:k]
        m = list(re.finditer(r'"([0-9a-f]+)"', row))[-1]          # the hardware datum is the last string of the row
        s = m.group(1)
        flipped = ('0' if s[0] != '0' else '1') + s[1:]
        (cdir / ('Neg_%s.v' % grp)).write_text(txt[:j] + row[:m.start(1)] + flipped + row[m.end(1):] + txt[k:])
        rc = coqc(base, cdir / ('Neg_%s.v' % grp), work / ('coq_neg_%s.log' % grp), cdir)
        return grp, rc
    neg_groups = [x for x in order if x in V170_GROUPS]
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        negres = dict(ex.map(neg_one, neg_groups))
    summary['negative_control'] = dict(groups=len(neg_groups), rejected=sorted(k for k, v in negres.items() if v != 0),
                                       not_rejected=sorted(k for k, v in negres.items() if v == 0))
    if summary['negative_control']['not_rejected']:
        fails.append('negative-control-not-rejected')
        summary['failed_groups'] = fails
    # which library function each group exercises
    summary['function_coverage'] = {
        'hvx_copy': ['copy', 'copyp'], 'hvx_vsplat': ['splat'], 'hvx_vand': ['and'], 'hvx_vor': ['or'], 'hvx_vror': ['ror'],
        'hvx_vshuffW': ['shuff'], 'hvx_loW': ['lohi'], 'hvx_hiW': ['lohi'], 'hvx_vlut32': ['lut'], 'hvx_vlut32or': ['lutor'],
        'hvx_load_u8': ['loadu_u8', 'loada_u8', 'loadu_u16', 'loadu_u64'], 'hvx_load_f32': ['loadu_f32', 'loada_f32'], 'hvx_load_i32': ['loadu_i32', 'loada_i32'],
        'hvx_store_u8': ['storeu_u8', 'storea_u8', 'storeu_u16', 'storeu_u64'], 'hvx_store_f32': ['storeu_f32', 'storea_f32'], 'hvx_store_i32': ['storeu_i32', 'storea_i32'],
        'hvx_vstu_bytes': ['vstu', 'vstu_n0'], 'hvx_align_down': ['loada_mask', 'storea_mask'],
        # v1.7.0
        'hvx_vmaxb': ['vmaxb'], 'hvx_vminb': ['vminb'], 'hvx_vmaxub': ['vmaxub'], 'hvx_vminub': ['vminub'], 'hvx_vsplatb': ['splatb'],
        'hvx_load_s8': ['loadu_s8', 'loada_s8'], 'hvx_store_s8': ['storeu_s8'], 'hvx_store_u32': ['storeu_u32'], 'hvx_vstu_words': ['vstu_w'],
        'hvx_ld_mix_rel': ['loadu_mix_u8', 'loadu_mix_s8', 'loada_mix_u8', 'loada_mix_s8', 'loadu_mix_holes_u8', 'loadu_mix_holes_s8']}
    summary['cases_per_function'] = {f: sum(per[x] for x in gs) for f, gs in summary['function_coverage'].items()}
    summary['all_groups_ok'] = not fails and not bad
    summary['secondary_all_identical'] = all(h.get('identical_to_primary', False) for h in summary['hardware'] if h['status'] == 'ok')
    (work / 'summary.json').write_text(json.dumps(summary, indent=1))
    print(json.dumps({k: v for k, v in summary.items() if k not in ('coq',)}, indent=1)[:3000])
    sys.exit(0 if summary['all_groups_ok'] else 1)


main()
