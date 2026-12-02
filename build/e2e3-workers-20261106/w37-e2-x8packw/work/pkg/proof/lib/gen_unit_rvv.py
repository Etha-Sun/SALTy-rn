#!/usr/bin/env python3
"""Development unit builder for the whole RVV kernel, v2 (full Inv/Assert annotation set).
usage: gen_unit_rvv.py <library dir> <lowered root> <vlen> <out dir>  (writes <out dir>/unit.c)"""
import re
import subprocess
import sys
from pathlib import Path

LIBDIR, LOWDIR, vlen, OUTDIR = Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]), Path(sys.argv[4])
HERE = Path(__file__).resolve().parent
OUTDIR.mkdir(parents=True, exist_ok=True)
subprocess.run([sys.executable, str(HERE / 'u4_rvv.py'), str(LIBDIR), str(LOWDIR), str(vlen), str(OUTDIR / 'unit4.c')], check=True)
base = (OUTDIR / 'unit4.c').read_text()
low = (LOWDIR / 'rvv/x8-packw-x8c8-gemm-goi-rvv.lowered.c').read_text()

PRE = '''
#define NULL 0
#define XNN_LIKELY(x) (x)
#define XNN_UNLIKELY(x) (x)
#define XNN_UNPREDICTABLE(x) (x)
#define assert(c) qcp_assert(c)
typedef unsigned long long uintptr_t;
typedef long long intptr_t;
/*@ Extern Coq (ofs2 : Z -> Z -> Z)
               (ofs3 : Z -> Z -> Z -> Z)
               (out_buf : Z -> Z -> list Z -> Assertion)
               (pbuf : list Z -> list Z -> Z -> list Z)
               (bnd_ok : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)
               (pack_refh : Z -> Z -> Z -> Z -> list Z -> Z -> list Z -> list Z -> list Z)
               (out_done : Z -> Z -> list Z -> Assertion)
               (out_rest : Z -> Z -> list Z -> Assertion)
               (hdr_slot : Z -> Z -> list Z -> Assertion)
               (hdr_out : Z -> Z -> list Z -> Assertion)
               (hdr_keep : Z -> Z -> list Z -> Assertion)
               (hdr_done : Z -> Z -> list Z -> Assertion)
               (hdr_val : Z -> list Z -> Z -> Z -> list Z -> list Z)
               (bytes_of_words : list Z -> list Z)
               (bwin_ok : Z -> Z -> Z -> Z -> Prop)
               (zeros : Z -> list Z)
               (zmin : Z -> Z -> Z)
               (zmax : Z -> Z -> Z)
               (bias_flag : Z -> Z -> Prop) */
'''.replace('L8', str(vlen // 4)).replace('L32', str(vlen // 16))


def fn(name):
    m = re.search(r'XNN_INLINE static [^\n]*\b%s\(' % name, low)
    start = m.start()
    end = low.index('\n}\n', start) + 3
    return low[start:end].replace('XNN_INLINE static ', '')


copy_bias = fn('xnn_x8c8_copy_bias__rvv').replace('{\n', '''
/*@ With (bb : Z) (nn : Z) (W : list Z)
    Require 1 <= nwords && nwords <= 8 && bwin_ok(bb, nn, (size_t)b, nwords) &&
            UIntArray::full(bb, nn, W) * UCharArray::undef_full(out, 4 * nwords)
    Ensure UIntArray::full(bb, nn, W) *
           hdr_out((size_t)out@pre, 4 * nwords@pre, bytes_of_words(sublist(((size_t)b@pre - bb) / 4, ((size_t)b@pre - bb) / 4 + nwords@pre, W))) */
{
  /*@ Assert nwords == nwords@pre && b == b@pre && out == out@pre && 1 <= nwords && nwords <= 8 && bb <= (size_t)b && ((size_t)b - bb) % 4 == 0 && ((size_t)b - bb) / 4 + nwords <= nn &&
        UIntArray::full(bb, nn, W) * UCharArray::undef_full(out, nwords * sizeof(unsigned int)) */
''', 1)
zero_bias = fn('xnn_x8c8_zero_bias__rvv').replace('{\n', '''
/*@ Require UCharArray::undef_full(out, 32)
    Ensure hdr_out((size_t)out@pre, 32, zeros(32)) */
{
  /*@ Assert out == out@pre && UCharArray::undef_full(out, 8 * sizeof(unsigned int)) */
''', 1)

at = low.index('void xnn_x8_packw_gemm_goi_ukernel_x8c8__rvv(')
body = low[at:]


# ------------------------------------------------------------------ shorthand
NB = 'NBv'
KB = '(64 * ((kc + 7) / 8))'
PAY = '(32 + 64 * ((kc + 7) / 8))'
BLK = 'BLKv'
NT = 'NTv'
NTg = 'NTv'
GG = '(g@pre - g)'
REF = 'pack_refh(g@pre, nc, kc, extra_bytes, X, hb, Bl, O0)'
TWO64 = '65536 * 65536 * 65536 * 65536'
PARS = ('nc == nc@pre && kc == kc@pre && nr == nr@pre && kr == kr@pre && sr == sr@pre && extra_bytes == extra_bytes@pre && '
        'bias == bias@pre && scale == scale@pre && params == params@pre && packed_weights == packed_weights@pre')
BND = ('bnd_ok(X, Bl, O0, wb, ob, bb, hb, g@pre, nc, kc, extra_bytes, NTv, (size_t)bias) && NBv == (nc + 7) / 8 && BLKv == 32 + 64 * ((kc + 7) / 8) + extra_bytes && '
       'nc != 0 && kc != 0 && g@pre != 0 && 0 <= extra_bytes && bias_flag(hb, (size_t)bias) && vsl_ok(%d, vf)' % (vlen // 8))
WT = 'UCharArray::full(wb, Zlength(X), X)'
BS = 'UIntArray::full(bb, Zlength(Bl), Bl)'


def done(d):
    return 'out_done(ob, zmin(%s, %s), sublist(0, zmin(%s, %s), %s))' % (d, NT, d, NT, REF)


def obuf(d):
    return 'out_buf(ob, NTv, pbuf(%s, O0, zmin(%s, NTv)))' % (REF, d)


def rest(d):
    return 'out_rest(ob + %s, zmax(0, %s - %s), sublist(zmin(%s, %s), %s, O0))' % (d, NT, d, d, NT, NT)


OUTER_D = 'ofs3(%s, %s, %s)' % (GG, NB, BLK)
QQ = '(ofs2(%s, %s) + (nc - n) / 8)' % (GG, NB)
INNER_D = 'ofs2(%s, %s)' % (QQ, BLK)
RES_OUTER = '%s * %s * %s' % (WT, BS, obuf(OUTER_D))
RES_INNER = '%s * %s * %s' % (WT, BS, obuf(INNER_D))

outer = ('1 <= g && g <= g@pre && %s && weights == wb + ofs3(%s, nc, kc) && out == ob + %s && b == bb + 4 * ofs3(hb, %s, nc) && bias_flag(hb, (size_t)b) && %s &&\n'
         '        %s') % (PARS, GG, OUTER_D, GG, BND, RES_OUTER)


def ipure(outoff='0', bplus='0'):
    return ('0 <= n && n <= nc && (nc - n) %% 8 == 0 && 1 <= g && g <= g@pre && %s && weights == wb + ofs3(%s, nc, kc) && '
            'w0 == wb + ofs3(%s, nc, kc) + ofs2(nc - n, kc) && out == ob + %s + %s && b == bb + 4 * ofs2(hb, ofs2(%s, nc) + (nc - n) + %s) && bias_flag(hb, (size_t)b) && %s') % (
        PARS, GG, GG, INNER_D, outoff, GG, bplus, BND)


inner = ipure() + ' &&\n        ' + RES_INNER
WDEF = ' && '.join('(size_t)w%d == (size_t)w0 + %d * kc' % (i, i) for i in range(1, 8))
WWIN = ' && '.join('wb <= (size_t)w%d && (size_t)w%d + kc <= wb + Zlength(X)' % (i, i) for i in range(8))
HSLOT = 'hdr_slot(out, 32, sublist(%s, %s + 32, O0))' % (INNER_D, INNER_D)
KPART = 'UCharArray::undef_full(pointer_offset(out, 32, signed char), %s)' % KB
RPART = 'out_rest(ob + %s + %s, %s - %s - %s, sublist(%s + %s, %s, O0))' % (INNER_D, PAY, NT, INNER_D, PAY, INNER_D, PAY, NT)
BASE_RES = '%s * %s * %s' % (WT, BS, done(INNER_D))
BWIN = 'bwin_ok(bb, Zlength(Bl), (size_t)b, %s)'


def hv(nrows):
    return 'hdr_val(hb, Bl, ofs2(%s, nc) + (nc - n), %s, sublist(%s, %s + 32, O0))' % (GG, nrows, INNER_D, INNER_D)


def A(pure, res):
    return '/*@ Assert %s &&\n        %s */\n' % (pure, res)


def blockstart(extra_pure):
    return A(ipure() + ' && ' + extra_pure, BASE_RES + ' * ' + HSLOT + ' * ' + KPART + ' * ' + RPART)


def then_branch(extra_pure, nw, hbytes):
    # header written by copy_bias: hbytes undef bytes, the rest of the header is kept
    keep = '' if hbytes == '32' else ' * hdr_keep(pointer_offset(out, 4 * %s, signed char), 32 - 4 * %s, sublist(%s + 4 * %s, %s + 32, O0))' % (nw, nw, INNER_D, nw, INNER_D)
    return A(ipure() + ' && hb == 1 && ' + (BWIN % nw) + ' && ' + extra_pure,
             BASE_RES + ' * UCharArray::undef_full(out, 4 * %s)' % nw + keep + ' * ' + KPART + ' * ' + RPART)


def else_branch(extra_pure):
    return A(ipure() + ' && hb == 0 && ' + extra_pure, BASE_RES + ' * UCharArray::undef_full(out, 32) * ' + KPART + ' * ' + RPART)


def after_header(extra_pure, nrows, bplus):
    return A(ipure('32', bplus) + ' && ' + extra_pure,
             BASE_RES + ' * hdr_done(ob + %s, 32, %s) * UCharArray::undef_full(out, %s) * %s' % (INNER_D, hv(nrows), KB, RPART))


wmain = WDEF + ' && ' + WWIN + ' && 8 <= n'

SPEC = '''
/*@ With (wb : Z) (X : list Z) (hb : Z) (bb : Z) (Bl : list Z) (ob : Z) (O0 : list Z) (NBv : Z) (BLKv : Z) (NTv : Z) (vf : Z -> Z)
    Require vsl_ok(%d, vf) && g != 0 && nc != 0 && kc != 0 && nr == 8 && kr == 8 && sr == 1 && weights != 0 && packed_weights != 0 && params != 0 &&
            weights == wb && packed_weights == ob && bias == bb && bias_flag(hb, (size_t)bias) && 0 <= extra_bytes &&
            NBv == (nc + 7) / 8 && BLKv == 32 + 64 * ((kc + 7) / 8) + extra_bytes && NTv == g * NBv * BLKv - extra_bytes &&
            bnd_ok(X, Bl, O0, wb, ob, bb, hb, g, nc, kc, extra_bytes, NTv, (size_t)bias) &&
            Zlength(X) == g * nc * kc && Zlength(Bl) == hb * g * nc && Zlength(O0) == NTv &&
            UCharArray::full(wb, g * nc * kc, X) * UIntArray::full(bb, hb * g * nc, Bl) * UCharArray::full(ob, NTv, O0)
    Ensure UCharArray::full(wb, g@pre * nc@pre * kc@pre, X) * UIntArray::full(bb, hb * g@pre * nc@pre, Bl) *
           UCharArray::full(ob, NTv, pack_refh(g@pre, nc@pre, kc@pre, extra_bytes@pre, X, hb, Bl, O0)) */
''' % (vlen // 8)
body = body.replace('const void* params)\n{\n', 'const void* params)' + SPEC + '{\n', 1)
# -------- main block
body = body.replace('  while (1) {', '  /*@ Assert %s */\n  /*@ Inv %s */\n  while (1) {' % (outer, outer), 1)
body = body.replace('    for (;n >= 8; n -= 8) {', '    /*@ Assert %s */\n    /*@ Inv %s */\n    for (;n >= 8; n -= 8) {' % (inner, inner), 1)
anchor = '      const int8_t* w7 = w6 + kc;\n'
assert body.count(anchor) == 2
body = body.replace(anchor, anchor + '      ' + blockstart(wmain).replace('\n', '\n      '), 1)
body = body.replace('      if XNN_LIKELY(b != NULL) {\n        xnn_x8c8_copy_bias__rvv(out, b, 8);',
                    '      if XNN_LIKELY(b != NULL) {\n        ' + then_branch(wmain, '8', '32').replace('\n', '\n        ') + 'xnn_x8c8_copy_bias__rvv(out, b, 8);', 1)
def sub1(text, a, b):
    assert text.count(a) >= 1, a
    return text.replace(a, b, 1)


body = sub1(body, '      } else {\n        xnn_x8c8_zero_bias__rvv(out);\n      }\n',
            '      } else {\n        ' + else_branch(wmain).replace('\n', '\n        ') + 'xnn_x8c8_zero_bias__rvv(out);\n      }\n')
body = sub1(body, '      out = xnn_x8c8_pack_k__rvv(w0, w1, w2, w3, w4, w5, w6, w7, kc, out);\n',
            '      ' + after_header(wmain, '8', '8').replace('\n', '\n      ') + 'out = xnn_x8c8_pack_k__rvv(w0, w1, w2, w3, w4, w5, w6, w7, kc, out);\n')


# -------- remainder block (1 <= n <= 7)
def rpure(extra_w, outoff='0', bplus='0'):
    return ipure(outoff, bplus) + ' && 1 <= n && n <= 7' + (' && ' + extra_w if extra_w else '')


def wclamp(k):
    return ' && '.join('(size_t)w%d == (size_t)w0 + zmin(%d, n - 1) * kc' % (i, i) for i in range(1, k + 1))


def clampA(k):
    return A(rpure(wclamp(k)), RES_INNER)


for k in range(1, 8):
    a = '        w%d = w%d;\n      }\n' % (k, k - 1)
    body = sub1(body, a, a + '      ' + clampA(k).replace('\n', '\n      '))
wrem = wclamp(7) + ' && ' + WWIN + ' && 1 <= n && n <= 7'
body = body.replace(
    '        w7 = w6;\n      }\n' + '      ' + clampA(7).replace('\n', '\n      '),
    '        w7 = w6;\n      }\n' + '      ' + clampA(7).replace('\n', '\n      ') + blockstart(wrem).replace('\n', '\n      ') if False else
    '        w7 = w6;\n      }\n' + '      ' + clampA(7).replace('\n', '\n      ') + '      ' + blockstart(wrem).replace('\n', '\n      '), 1)
body = sub1(body, '      if XNN_LIKELY(b != NULL) {\n        xnn_x8c8_copy_bias__rvv(out, b, n);',
            '      if XNN_LIKELY(b != NULL) {\n        ' + then_branch(wrem, 'n', '4n').replace('\n', '\n        ') + 'xnn_x8c8_copy_bias__rvv(out, b, n);')
body = sub1(body, '      } else {\n        xnn_x8c8_zero_bias__rvv(out);\n      }\n',
            '      } else {\n        ' + else_branch(wrem).replace('\n', '\n        ') + 'xnn_x8c8_zero_bias__rvv(out);\n      }\n')
K_CALL = '      out = xnn_x8c8_pack_k__rvv(w0, w1, w2, w3, w4, w5, w6, w7, kc, out);\n'
k_at = body.rindex(K_CALL)
body = body[:k_at] + '      ' + after_header(wrem, 'n', 'n').replace('\n', '\n      ') + K_CALL[:0] + body[k_at:]
body_unused = (body, '      ' + after_header(wrem, 'n', 'n').replace('\n', '\n      ') + 'out = xnn_x8c8_pack_k__rvv(w0, w1, w2, w3, w4, w5, w6, w7, kc, out);\n')
NEXT = 'ofs3(%s + 1, %s, %s)' % (GG, NB, BLK)
join_pure = ('0 <= n && n <= 7 && (nc - n) %% 8 == 0 && 1 <= g && g <= g@pre && %s && weights == wb + ofs3(%s, nc, kc) && '
             'w0 == wb + ofs3(%s, nc, kc) + ofs2(nc - n, kc) && out == ob + %s && b == bb + 4 * ofs3(hb, %s + 1, nc) && bias_flag(hb, (size_t)b) && %s') % (
    PARS, GG, GG, NEXT, GG, BND)
join_res = '%s * %s * %s' % (WT, BS, obuf(NEXT))
body = sub1(body, '    weights = (const int8_t*)((uintptr_t) weights + nc * kc);\n',
            '    ' + A(join_pure, join_res).replace('\n', '\n    ') + 'weights = (const int8_t*)((uintptr_t) weights + nc * kc);\n')

Path(str(OUTDIR / 'unit.c') + '.raw').write_text(base + PRE + '\n' + copy_bias + '\n' + zero_bias + '\n/* KERNEL */\n' + body)
# (T1 resolved: rule R65 --unsigned-intptr-arith of rvv_ptr_lower v1.23.4; no dev substitution any more)
subprocess.run(['gcc', '-x', 'c', '-E', '-P', '-CC', '-nostdinc', str(OUTDIR / 'unit.c') + '.raw', '-o', str(OUTDIR / 'unit.c')], check=True)
