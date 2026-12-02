#!/usr/bin/env python3
"""The HVX unit of the package: K helper + bias helpers + kernel, annotated for QCP (annotation comments only; no C token of the rule tool output changes).
usage: gen_unit_hvx.py <library root> <lowered root> <out dir>"""
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = Path(sys.argv[1])
LOW = Path(sys.argv[2])
OUT = Path(sys.argv[3])
OUT.mkdir(parents=True, exist_ok=True)
# the K unit (safe_load_u64 + K helper) provides header, preamble and both helpers; it reads the same rule tool output
subprocess.run([sys.executable, str(HERE / 'gen_unit_hvx_k.py'), str(LIB), str(LOW), str(OUT / 'kpart')], check=True, stdout=subprocess.DEVNULL)
base = (OUT / 'kpart' / 'unit.c.raw').read_text()
low = (LOW / 'hvx/x8-packw-x8c8-gemm-goi-hvx.lowered.c').read_text()


def fn(name):
    m = re.search(r'XNN_INLINE static [^\n]*\b%s\(' % name, low)
    start = m.start()
    end = low.index('\n}\n', start) + 3
    return low[start:end].replace('XNN_INLINE static ', '')


# ---------------------------------------------------------------- bias helpers
copy_bias = fn('xnn_x8c8_copy_bias__hvx').replace('{\n', """
/*@ With (bb : Z) (nn : Z) (W : list Z) (ob : Z)
    Require 1 <= nwords && nwords <= 8 && Zlength(W) == nn && bwin_ok(bb, nn, (size_t)b, nwords) && out == ob &&
            UIntArray::full(bb, nn, W) * UCharArray::undef_full(ob, 4 * nwords)
    Ensure UIntArray::full(bb, nn, W) *
           hdr_out(ob, 4 * nwords@pre, bytes_of_words(sublist(((size_t)b@pre - bb) / 4, ((size_t)b@pre - bb) / 4 + nwords@pre, W))) */
{
""", 1)
SB = '(((size_t)b@pre - bb) / 4)'
WIN = 'sublist(SB, SB + nwords, W)'.replace('SB', SB)
BPRE = 'bpre(bb, SB, sublist(0, SB, W))'.replace('SB', SB)
BPOST = 'bpost(pointer_offset(b, nwords, unsigned int), nn - SB - nwords, sublist(SB + nwords, nn, W))'.replace('SB', SB)
CPURE = '1 <= nwords && nwords <= 8 && Zlength(W) == nn && nwords == nwords@pre && b == b@pre && out == ob && bwin_ok(bb, nn, (size_t)b, nwords) && ((size_t)b - bb) / 4 + nwords <= nn'


def cres(nbv):
    return ('%s * UIntArray::full(b, nwords, %s) * %s * UCharArray::full(ob, 4 * %s, bytes_of_words(sublist(%s, %s + %s, W))) * '
            'UCharArray::undef_full(pointer_offset(ob, %s * sizeof(unsigned int), signed char), 4 * nwords - 4 * %s)') % (BPRE, WIN, BPOST, nbv, SB, SB, nbv, nbv, nbv)


copy_bias = copy_bias.replace('  for (size_t nb = 0; nb < nwords; ++nb) {',
                              """  /*@ Assert 0 <= 0 && 0 <= nwords && %s &&
        %s */
  /*@ Inv 0 <= nb && nb <= nwords && %s &&
        %s */
  for (size_t nb = 0; nb < nwords; ++nb) {""" % (CPURE, cres('0'), CPURE, cres('nb')), 1)
zero_bias = fn('xnn_x8c8_zero_bias__hvx').replace('{\n', '''
/*@ With (ob : Z)
    Require out == ob && UCharArray::undef_full(ob, 32)
    Ensure hdr_out(ob, 32, zeros(32)) */
{
''', 1)

at = low.index('void xnn_x8_packw_gemm_goi_ukernel_x8c8__hvx(')
body = low[at:]

# ------------------------------------------------------------------ shorthand (as the RVV kernel unit)
NB = 'NBv'
KB = '(64 * ((kc + 7) / 8))'
PAY = '(32 + 64 * ((kc + 7) / 8))'
BLK = 'BLKv'
NT = 'NTv'
GG = '(g@pre - g)'
REF = 'pack_refh(g@pre, nc, kc, extra_bytes, X, hb, Bl, O0)'
PARS = ('nc == nc@pre && kc == kc@pre && nr == nr@pre && kr == kr@pre && sr == sr@pre && extra_bytes == extra_bytes@pre && '
        'bias == bias@pre && scale == scale@pre && params == params@pre && packed_weights == packed_weights@pre')
BND = ('bnd_ok(X, Bl, O0, wb, ob, bb, hb, g@pre, nc, kc, extra_bytes, NTv, (size_t)bias) && NBv == (nc + 7) / 8 && BLKv == 32 + 64 * ((kc + 7) / 8) + extra_bytes && '
       'nc != 0 && kc != 0 && g@pre != 0 && 0 <= extra_bytes && bias_flag(hb, (size_t)bias)')
WT = 'UCharArray::full(wb, Zlength(X), X)'
BS = 'UIntArray::full(bb, Zlength(Bl), Bl)'


def done(d):
    return 'out_done(ob, zmin(%s, %s), sublist(0, zmin(%s, %s), %s))' % (d, NT, d, NT, REF)


def obuf(d):
    return 'out_buf(ob, NTv, pbuf(%s, O0, zmin(%s, NTv)))' % (REF, d)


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
/*@ With (wb : Z) (X : list Z) (hb : Z) (bb : Z) (Bl : list Z) (ob : Z) (O0 : list Z) (NBv : Z) (BLKv : Z) (NTv : Z)
    Require g != 0 && nc != 0 && kc != 0 && nr == 8 && kr == 8 && sr == 1 && weights != 0 && packed_weights != 0 && params != 0 &&
            weights == wb && packed_weights == ob && bias == bb && bias_flag(hb, (size_t)bias) && 0 <= extra_bytes &&
            NBv == (nc + 7) / 8 && BLKv == 32 + 64 * ((kc + 7) / 8) + extra_bytes && NTv == g * NBv * BLKv - extra_bytes &&
            bnd_ok(X, Bl, O0, wb, ob, bb, hb, g, nc, kc, extra_bytes, NTv, (size_t)bias) &&
            Zlength(X) == g * nc * kc && Zlength(Bl) == hb * g * nc && Zlength(O0) == NTv &&
            UCharArray::full(wb, g * nc * kc, X) * UIntArray::full(bb, hb * g * nc, Bl) * UCharArray::full(ob, NTv, O0)
    Ensure UCharArray::full(wb, g@pre * nc@pre * kc@pre, X) * UIntArray::full(bb, hb * g@pre * nc@pre, Bl) *
           UCharArray::full(ob, NTv, pack_refh(g@pre, nc@pre, kc@pre, extra_bytes@pre, X, hb, Bl, O0)) */
'''
body = body.replace('const void* params)\n{\n', 'const void* params)' + SPEC + '{\n', 1)
body = body.replace('  while (1) {', '  /*@ Assert %s */\n  /*@ Inv %s */\n  while (1) {' % (outer, outer), 1)
body = body.replace('    for (;n >= 8; n -= 8) {', '    /*@ Assert %s */\n    /*@ Inv %s */\n    for (;n >= 8; n -= 8) {' % (inner, inner), 1)
anchor = '      const int8_t* w7 = w6 + kc;\n'
assert body.count(anchor) == 2
body = body.replace(anchor, anchor + '      ' + blockstart(wmain).replace('\n', '\n      '), 1)
body = body.replace('      if XNN_LIKELY(b != NULL) {\n        xnn_x8c8_copy_bias__hvx(out, b, 8);',
                    '      if XNN_LIKELY(b != NULL) {\n        ' + then_branch(wmain, '8', '32').replace('\n', '\n        ') + 'xnn_x8c8_copy_bias__hvx(out, b, 8) /*@ where ob = out */;', 1)


def sub1(text, a, b):
    assert text.count(a) >= 1, a
    return text.replace(a, b, 1)


body = sub1(body, '      } else {\n        xnn_x8c8_zero_bias__hvx(out);\n      }\n',
            '      } else {\n        ' + else_branch(wmain).replace('\n', '\n        ') + 'xnn_x8c8_zero_bias__hvx(out) /*@ where ob = out */;\n      }\n')
body = sub1(body, '      out = xnn_x8c8_pack_k__hvx(w0, w1, w2, w3, w4, w5, w6, w7, kc, out);\n',
            '      ' + after_header(wmain, '8', '8').replace('\n', '\n      ') + 'out = xnn_x8c8_pack_k__hvx(w0, w1, w2, w3, w4, w5, w6, w7, kc, out) /*@ where ob = out */;\n')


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
a = '        w7 = w6;\n      }\n' + '      ' + clampA(7).replace('\n', '\n      ')
body = sub1(body, a, a + '      ' + blockstart(wrem).replace('\n', '\n      '))
body = sub1(body, '      if XNN_LIKELY(b != NULL) {\n        xnn_x8c8_copy_bias__hvx(out, b, n);',
            '      if XNN_LIKELY(b != NULL) {\n        ' + then_branch(wrem, 'n', '4n').replace('\n', '\n        ') + 'xnn_x8c8_copy_bias__hvx(out, b, n) /*@ where ob = out */;')
body = sub1(body, '      } else {\n        xnn_x8c8_zero_bias__hvx(out);\n      }\n',
            '      } else {\n        ' + else_branch(wrem).replace('\n', '\n        ') + 'xnn_x8c8_zero_bias__hvx(out) /*@ where ob = out */;\n      }\n')
K_CALL = '      out = xnn_x8c8_pack_k__hvx(w0, w1, w2, w3, w4, w5, w6, w7, kc, out);\n'
k_at = body.rindex(K_CALL)
body = body[:k_at] + '      ' + after_header(wrem, 'n', 'n').replace('\n', '\n      ') + K_CALL.replace(', out);', ', out) /*@ where ob = out */;') + body[k_at + len(K_CALL):]
NEXT = 'ofs3(%s + 1, %s, %s)' % (GG, NB, BLK)
join_pure = ('0 <= n && n <= 7 && (nc - n) %% 8 == 0 && 1 <= g && g <= g@pre && %s && weights == wb + ofs3(%s, nc, kc) && '
             'w0 == wb + ofs3(%s, nc, kc) + ofs2(nc - n, kc) && out == ob + %s && b == bb + 4 * ofs3(hb, %s + 1, nc) && bias_flag(hb, (size_t)b) && %s') % (
    PARS, GG, GG, NEXT, GG, BND)
join_res = '%s * %s * %s' % (WT, BS, obuf(NEXT))
body = sub1(body, '    weights = (const int8_t*)((uintptr_t) weights + nc * kc);\n',
            '    ' + A(join_pure, join_res).replace('\n', '\n    ') + 'weights = (const int8_t*)((uintptr_t) weights + nc * kc);\n')

raw = base + '\n' + copy_bias + '\n' + zero_bias + '\n/* KERNEL */\n' + body
(OUT / 'unit.c.raw').write_text(raw)
(OUT / 'header.txt').write_text((OUT / 'kpart' / 'header.txt').read_text())
subprocess.run(['gcc', '-x', 'c', '-E', '-P', '-CC', '-nostdinc', '-I', str(LIB / 'hvx'), str(OUT / 'unit.c.raw'), '-o', str(OUT / 'unit.c')], check=True)
print(OUT / 'unit.c')
