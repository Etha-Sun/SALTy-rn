#!/usr/bin/env python3
"""Development unit builder for the whole x86 AVX2 kernel (X-C form of the rule tool), annotated for QCP.
usage: gen_unit_x86.py <library dir> <lowered root> <out dir>  (writes <out dir>/unit.c)"""
import re
import subprocess
import sys
from pathlib import Path

LIB = Path(sys.argv[1])
LOWDIR = Path(sys.argv[2])
OUTDIR = Path(sys.argv[3])
OUTDIR.mkdir(parents=True, exist_ok=True)
UNIT = str(OUTDIR / 'unit.c')
low = (LOWDIR / 'x86/x8-packw-x8c8-gemm-goi-avx2.normalized.c').read_text()

hdr = ('#define VEKTO_X86_BYTES_UCHAR\n#define VEKTO_COMMON_BYTES_UCHAR\n' + (LIB / 'x86/x86_contracts.h').read_text() + '\n' +
       (LIB / 'x86/x86_named_contracts.h').read_text() + '\n' + (LIB / 'common/common_contracts.h').read_text() + '\n' +
       (LIB / 'common/common_contracts_v170.h').read_text() + '\n' + (LIB / 'common/common_contracts_v171.h').read_text() + '\n')

PRE = '''
/*@ Import Coq Require Import PackwRef.PackwRef */
/*@ Import Coq Require Import PackwRef.PackwK */
/*@ Import Coq Require Import PackwRef.PackwX86 */
/*@ Import Coq Require Import PackwRegsX86.Regs */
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
               (zeros : Z -> list Z)
               (zmin : Z -> Z -> Z)
               (zmax : Z -> Z -> Z)
               (bias_flag : Z -> Z -> Prop)
               (out_pfx : Z -> Z -> list Z -> Assertion)
               (pack_k8 : Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z)
               (bpre : Z -> Z -> list Z -> Assertion)
               (bpost : Z -> Z -> list Z -> Assertion)
               (wts_ok : list Z -> Prop)
               (hdr_wr : Z -> Z -> list Z -> Assertion)
               (kout : Z -> Z -> list Z -> Assertion) */
#define NULL 0
#define XNN_LIKELY(x) (x)
#define XNN_UNLIKELY(x) (x)
#define XNN_UNPREDICTABLE(x) (x)
#define XNN_INLINE inline
#define assert(c) qcp_assert(c)
#define _MM_SHUFFLE(z, y, x, w) (((z) << 6) | ((y) << 4) | ((x) << 2) | (w))
typedef unsigned long long uintptr_t;
typedef long long intptr_t;
typedef long long int64_t;
typedef unsigned char uint8_t;
typedef signed char int8_t;
typedef unsigned int uint32_t;
void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;
'''


def fn(name, text):
    m = re.search(r'XNN_INLINE static [^\n]*\b%s\(' % name, text)
    start = m.start()
    end = text.index('\n}\n', start) + 3
    return text[start:end].replace('XNN_INLINE static ', '')


safe = fn('safe_load_u64', low).replace('{\n', '''
/*@ With (b : Z) (ii : Z) (m : Z) (T : list Z)
    Require 0 <= n && n <= 8 && address == pointer_offset(b, ii, unsigned char) && 0 <= ii && ii + n <= m && UCharArray::full(b, m, T)
    Ensure __return == le_word(T, ii, n@pre) && UCharArray::full(b, m, T) */
{
''', 1)
safe = safe.replace('  for (size_t i = 0; i < n; ++i) {', '''  /*@ Assert 0 <= 0 && 0 <= n && n <= 8 && n == n@pre && address == address@pre && bytes == address@pre && address@pre == pointer_offset(b, ii, unsigned char) && 0 <= ii && ii + n <= m && value == 0 && Zlength(T) == m &&
        out_pfx(b, ii, sublist(0, ii, T)) * UCharArray::full(address, n, sublist(ii, ii + n, T)) * out_rest(pointer_offset(b, ii + n, unsigned char), m - ii - n, sublist(ii + n, m, T)) */
  /*@ Inv 0 <= i && i <= n && n <= 8 && n == n@pre && address == address@pre && bytes == address@pre && address@pre == pointer_offset(b, ii, unsigned char) && 0 <= ii && ii + n <= m && value == le_word(sublist(ii, ii + n, T), 0, i) && Zlength(T) == m &&
        out_pfx(b, ii, sublist(0, ii, T)) * UCharArray::full(address, n, sublist(ii, ii + n, T)) * out_rest(pointer_offset(b, ii + n, unsigned char), m - ii - n, sublist(ii + n, m, T)) */
  for (size_t i = 0; i < n; ++i) {''', 1)
safe = safe.replace('  assert(n <= sizeof(uint64_t));\n', '  assert(n <= sizeof(uint64_t));\n', 1)

at = low.index('void xnn_x8_packw_gemm_goi_ukernel_x8c8__avx2(')
body = low[at:]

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
       'nc != 0 && kc != 0 && g@pre != 0 && 0 <= extra_bytes && bias_flag(hb, (size_t)bias) && wts_ok(X) && ob % 4 == 0 && extra_bytes % 4 == 0')  # last two: DEV-ONLY candidate [VEKTO-C-xpw-align], not in spec.c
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
BW = 'bb <= (size_t)b && ((size_t)b - bb) % 4 == 0 && ((size_t)b - bb) / 4 + {0} <= Zlength(Bl)'
ALIGN = 'ob % 4 == 0'  # was packed_weights % 4 (not provable at the Assert: QCP drops packed_weights == ob); DEV-ONLY align candidate


def hv(nrows):
    return 'hdr_val(hb, Bl, ofs2(%s, nc) + (nc - n), %s, sublist(%s, %s + 32, O0))' % (GG, nrows, INNER_D, INNER_D)


def A(pure, res):
    return '/*@ Assert %s &&\n        %s */\n' % (pure, res)


def blockstart(extra_pure):
    return A(ipure() + ' && ' + extra_pure, BASE_RES + ' * ' + HSLOT + ' * ' + KPART + ' * ' + RPART)


def then_branch_main(extra_pure):
    return A(ipure() + ' && hb == 1 && ' + BW.format('8') + ' && ' + extra_pure,
             BASE_RES + ' * UCharArray::undef_full(pointer_offset(out, 0, signed char), 32) * ' + KPART + ' * ' + RPART)


def else_branch(extra_pure):
    return A(ipure() + ' && hb == 0 && ' + extra_pure, BASE_RES + ' * UCharArray::undef_full(pointer_offset(out, 0, signed char), 32) * ' + KPART + ' * ' + RPART)


def after_header(extra_pure, nrows, bplus):
    return A(ipure('32', bplus) + ' && ' + extra_pure,
             BASE_RES + ' * hdr_done(ob + %s, 32, %s) * UCharArray::undef_full(pointer_offset(out, 0, signed char), %s) * %s' % (INNER_D, hv(nrows), KB, RPART))


wmain = WDEF + ' && ' + WWIN + ' && 8 <= n'

SPEC = '''
/*@ With (wb : Z) (X : list Z) (hb : Z) (bb : Z) (Bl : list Z) (ob : Z) (O0 : list Z) (NBv : Z) (BLKv : Z) (NTv : Z)
    Require g != 0 && nc != 0 && kc != 0 && nr == 8 && kr == 8 && sr == 1 && weights != 0 && packed_weights != 0 && params != 0 &&
            weights == wb && packed_weights == ob && bias == bb && bias_flag(hb, (size_t)bias) && 0 <= extra_bytes &&
            NBv == (nc + 7) / 8 && BLKv == 32 + 64 * ((kc + 7) / 8) + extra_bytes && NTv == g * NBv * BLKv - extra_bytes &&
            bnd_ok(X, Bl, O0, wb, ob, bb, hb, g, nc, kc, extra_bytes, NTv, (size_t)bias) &&
            Zlength(X) == g * nc * kc && Zlength(Bl) == hb * g * nc && Zlength(O0) == NTv && ob % 4 == 0 && extra_bytes % 4 == 0 &&
            UCharArray::full(wb, g * nc * kc, X) * UIntArray::full(bb, hb * g * nc, Bl) * UCharArray::full(ob, NTv, O0)
    Ensure UCharArray::full(wb, g@pre * nc@pre * kc@pre, X) * UIntArray::full(bb, hb * g@pre * nc@pre, Bl) *
           UCharArray::full(ob, NTv, pack_refh(g@pre, nc@pre, kc@pre, extra_bytes@pre, X, hb, Bl, O0)) */
'''
body = body.replace('const void* params)\n{\n', 'const void* params)' + SPEC + '{\n', 1)
body = body.replace('  while (1) {', '  /*@ Assert %s */\n  /*@ Inv %s */\n  while (1) {' % (outer, outer), 1)
body = body.replace('    for (;n >= 8; n -= 8) {', '    /*@ Assert %s */\n    /*@ Inv %s */\n    for (;n >= 8; n -= 8) {' % (inner, inner), 1)


def sub1(text, a, b):
    assert text.count(a) >= 1, a
    return text.replace(a, b, 1)


anchor = '      const int8_t* w7 = w6 + kc;\n'
assert body.count(anchor) == 2
body = body.replace(anchor, anchor + '      ' + blockstart(wmain).replace('\n', '\n      '), 1)

# ---- main block header
body = sub1(body, '      if XNN_LIKELY(b != NULL) {\n        __m256i vb0;\n',
            '      if XNN_LIKELY(b != NULL) {\n        ' + then_branch_main(wmain).replace('\n', '\n        ') + '__m256i vb0;\n')
body = sub1(body, 'qcpo__mm256_loadu_si256(&vb0, (const __m256i*) (b + 0));',
            'qcpo__mm256_loadu_si256(&vb0, (const __m256i*) (b + 0)) /*@ where(u32) b = bb, i = ((size_t)b - bb) / 4, n = Zlength(Bl), T = Bl */;')
body = sub1(body, '      } else {\n        __m256i qcpv_h1;\n',
            '      } else {\n        ' + else_branch(wmain).replace('\n', '\n        ') + '__m256i qcpv_h1;\n')

# ---- remainder block clamps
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

# remainder bias: scalar word copy through a uint32_t view of the (4 byte aligned) output
SV = 'ofs2(hb, ofs2(%s, nc) + (nc - n) + 0)' % GG
WIN = 'sublist(%s, %s + n, Bl)' % (SV, SV)
BASE_B = '%s * bpre(bb, %s, sublist(0, %s, Bl)) * UIntArray::full(pointer_offset(b, 0, unsigned int), n, %s) * bpost(pointer_offset(b, n, unsigned int), Zlength(Bl) - %s - n, sublist(%s + n, Zlength(Bl), Bl)) * %s' % (WT, SV, SV, WIN, SV, SV, done(INNER_D))
KEEP = 'hdr_keep(pointer_offset(out, 4 * n, signed char), 32 - 4 * n, sublist(%s + 4 * n, %s + 32, O0))' % (INNER_D, INNER_D)
RN_PURE = ipure() + ' && hb == 1 && ' + BW.format('n') + ' && ' + ALIGN + ' && ' + wrem
rem_then = A(RN_PURE, BASE_B.replace('bpre(', 'bpre(') + ' * UIntArray::undef_full(pointer_offset(out, 0, unsigned int), n) * ' + KEEP + ' * ' + KPART + ' * ' + RPART)
rem_then_src = A(ipure() + ' && hb == 1 && ' + BW.format('n') + ' && ' + ALIGN + ' && ' + wrem,
                 BASE_RES + ' * UCharArray::undef_full(pointer_offset(out, 0, signed char), 4 * n) * ' + KEEP + ' * ' + KPART + ' * ' + RPART)
rem_inv_pure = '0 <= nb && nb <= n && ' + RN_PURE
OUTA = 'ob + %s' % INNER_D
BA = 'bb + 4 * %s' % SV
BASE_B_OB = '%s * bpre(bb, %s, sublist(0, %s, Bl)) * UIntArray::full(pointer_offset(%s, 0, unsigned int), n, %s) * bpost(pointer_offset(%s, n, unsigned int), Zlength(Bl) - %s - n, sublist(%s + n, Zlength(Bl), Bl)) * %s' % (WT, SV, SV, BA, WIN, BA, SV, SV, done(INNER_D))
KEEP_OB = 'hdr_keep(pointer_offset(%s, 4 * n, signed char), 32 - 4 * n, sublist(%s + 4 * n, %s + 32, O0))' % (OUTA, INNER_D, INNER_D)
KPART_OB = 'UCharArray::undef_full(pointer_offset(%s, 32, signed char), %s)' % (OUTA, KB)
rem_inv_res = BASE_B_OB + ' * hdr_wr(%s, nb, sublist(%s, %s + nb, Bl)) * UIntArray::undef_full(pointer_offset(%s, nb, unsigned int), n - nb) * %s * %s * %s' % (OUTA, SV, SV, OUTA, KEEP_OB, KPART_OB, RPART)
BASE_B_VAR = '%s * bpre(bb, %s, sublist(0, %s, Bl)) * UIntArray::full(b, n, %s) * bpost(pointer_offset(b, n, unsigned int), Zlength(Bl) - %s - n, sublist(%s + n, Zlength(Bl), Bl)) * %s' % (WT, SV, SV, WIN, SV, SV, done(INNER_D))
rem_body_pre = '/*@ Assert nb < n && %s &&\n        %s */\n' % (rem_inv_pure, BASE_B_VAR + ' * hdr_wr(%s, nb, sublist(%s, %s + nb, Bl)) * undef_data_at(pointer_offset(%s, nb, unsigned int), uint32_t) * UIntArray::undef_full(pointer_offset(%s, nb + 1, unsigned int), n - nb - 1) * %s * %s * %s' % (OUTA, SV, SV, 'out', 'out', KEEP_OB, KPART_OB, RPART))
rem_body_post = '/*@ Assert nb < n && %s &&\n        %s */\n' % (rem_inv_pure, BASE_B_VAR + ' * hdr_wr(%s, nb, sublist(%s, %s + nb, Bl)) * store(pointer_offset(%s, nb, unsigned int), uint32_t, Znth(%s + nb, Bl, 0)) * UIntArray::undef_full(pointer_offset(%s, nb + 1, unsigned int), n - nb - 1) * %s * %s * %s' % (OUTA, SV, SV, 'out', SV, 'out', KEEP_OB, KPART_OB, RPART))
rem_pre = '/*@ Assert nb == n && %s &&\n        %s */\n' % (RN_PURE, BASE_B_OB + ' * hdr_wr(%s, 0, sublist(%s, %s + 0, Bl)) * UIntArray::undef_full(pointer_offset(%s, 0, unsigned int), n - 0) * %s * %s * %s' % (OUTA, SV, SV, OUTA, KEEP_OB, KPART_OB, RPART))
rem_pre = rem_pre.replace('ofs2(hb, ', 'ofs2(1, ')
rem_body_pre = rem_body_pre.replace('ofs2(hb, ', 'ofs2(1, ')
rem_body_post = rem_body_post.replace('ofs2(hb, ', 'ofs2(1, ')
rem_loop = '/*@ Inv %s &&\n        %s */\n' % (rem_inv_pure, rem_inv_res)
rem_then_src = rem_then_src.replace('ofs2(hb, ', 'ofs2(1, ')
rem_then = rem_then.replace('ofs2(hb, ', 'ofs2(1, ')
rem_loop = rem_loop.replace('ofs2(hb, ', 'ofs2(1, ')
a = '      if XNN_LIKELY(b != NULL) {\n        size_t nb = n;\n        for (nb = 0; nb < n; ++nb) {\n          ((uint32_t*) out)[nb] = b[nb];\n        }\n        b += n;\n      } else {\n        __m256i qcpv_h14;\n'
assert a in body
body = body.replace(a, '      if XNN_LIKELY(b != NULL) {\n        ' + rem_then_src.replace('\n', '\n        ') +
                    rem_then.replace('\n', '\n        ') +
                    'size_t nb = n;\n        ' + rem_pre.replace('\n', '\n        ') + rem_loop.replace('\n', '\n        ') + 'for (nb = 0; nb < n; ++nb) {\n          ' + rem_body_pre.replace('\n', '\n          ') + '((uint32_t*) out)[nb] = b[nb];\n          ' + rem_body_post.replace('\n', '\n          ') + '}\n        b += n;\n      } else {\n        ' +
                    else_branch(wrem).replace('\n', '\n        ') + '__m256i qcpv_h14;\n', 1)
body = body.replace('(int64_t) unaligned_load_u64', '(int64_t) unaligned_load_u64')

# ---- the two K sections (identical code in the main block and the NC remainder block)


def OFS(i, rem):
    base = 'ofs3(%s, nc, kc) + ofs2(nc - n, kc)' % GG
    if i == 0:
        return base
    return base + ' + ' + (('%d * kc' % i) if not rem else ('zmin(%d, n - 1) * kc' % i))


def PK(rem):
    return 'pack_k8(kc, X, %s)' % ', '.join(OFS(i, rem) for i in range(8))


def kpure(rem, bplus):
    p = ('0 <= n && n <= nc && (nc - n) %% 8 == 0 && 1 <= g && g <= g@pre && %s && weights == wb + ofs3(%s, nc, kc) && b == bb + 4 * ofs2(hb, ofs2(%s, nc) + (nc - n) + %s) && '
         'bias_flag(hb, (size_t)b) && %s') % (PARS, GG, GG, bplus, BND)
    if rem:
        p += ' && 1 <= n && n <= 7'
    else:
        p += ' && 8 <= n'
    p += ' && ' + ' && '.join('0 <= wb + %s && wb + %s + kc <= wb + Zlength(X)' % (OFS(i, rem), OFS(i, rem)) for i in range(8))
    return p


def kinv(rem, step, parts=0):
    """parts = 0: loop invariant form (one undef block); parts = p: p undef blocks of 32 bytes (one per 32-byte store) and the rest."""
    bplus = 'n' if rem else '8'
    d = '(kc - k)'
    pure = (kpure(rem, bplus) + ' && 0 <= k && k <= kc && %s %% %d == 0 && out == ob + %s + 32 + 8 * %s && ' % (d, step, INNER_D, d) +
            ' && '.join('(size_t)w%d == wb + %s + %s' % (i, OFS(i, rem), d) for i in range(8)))
    base = 'ob + %s + 32 + 8 * %s' % (INNER_D, d)
    if parts == 0:
        und = 'UCharArray::undef_full(pointer_offset(%s, 0, signed char), %s - 8 * %s)' % (base, KB, d)
    else:
        und = ' * '.join('UCharArray::undef_full(pointer_offset(%s, %d, signed char), 32)' % (base, 32 * j) for j in range(parts))
        und += ' * UCharArray::undef_full(pointer_offset(%s, %d, signed char), %s - 8 * %s - %d)' % (base, 32 * parts, KB, d, 32 * parts)
    res = (BASE_RES + ' * hdr_done(ob + %s, 32, %s) * out_pfx(ob + %s + 32, 8 * %s, sublist(0, 8 * %s, %s)) * %s * %s' % (
        INNER_D, hv("n" if rem else "8"), INNER_D, d, d, PK(rem), und, RPART))
    return pure, res


def body_assert(rem, step, parts, extra):
    p, r = kinv(rem, step, parts)
    return '/*@ Assert %s && %s &&\n        %s */\n' % (p, extra, r)


def kafter(rem):
    bplus = 'n' if rem else '8'
    pure = kpure(rem, bplus) + ' && 0 <= k && k < 8 && (kc - k) %% 8 == 0 && out == ob + %s + 32 + %s && ' % (INNER_D, KB) + ' && '.join('(size_t)w%d == wb + %s + kc' % (i, OFS(i, rem)) for i in range(8))
    res = BASE_RES + ' * hdr_done(ob + %s, 32, %s) * kout(ob + %s + 32, %s, %s) * %s' % (INNER_D, hv('n' if rem else '8'), INNER_D, KB, PK(rem), RPART)
    return pure, res


def inv_pair(rem, step):
    p, r = kinv(rem, step)
    return '/*@ Assert %s &&\n        %s */\n/*@ Inv %s &&\n        %s */\n' % (p, r, p, r)


def ktext(rem):
    return None


K32A = '      size_t k = kc;\n      // KC main loop multiple of 8x32\n      for (; k >= 32; k -= 32) {\n'
K8A = '      // KC main loop multiple of 8x8\n      for (; k >= 8; k -= 8) {\n'
KRA = '      // KC remainder of 1..7\n      if (k != 0) {\n        assert(k >= 1 && k <= 7);\n'
for k_i in range(2):
    rem = (k_i == 1)
    # the first occurrence of each anchor is the main block, the next one the remainder block
    body = body.replace('      size_t k = kc;\n      // KC main loop multiple of 8x32\n', '      size_t k = kc;\n      // KC main loop multiple of 8x32\n#KINV32%d\n' % k_i, 1) if False else body
parts32 = body.split(K32A)
assert len(parts32) == 3
body = parts32[0]
for k_i in range(2):
    rem = (k_i == 1)
    body += ('      size_t k = kc;\n      // KC main loop multiple of 8x32\n      ' + inv_pair(rem, 32).replace('\n', '\n      ') + 'for (; k >= 32; k -= 32) {\n        ' +
             body_assert(rem, 32, 8, 'k >= 32').replace('\n', '\n        ') + parts32[k_i + 1])
parts8 = body.split(K8A)
assert len(parts8) == 3
body = parts8[0]
for k_i in range(2):
    rem = (k_i == 1)
    body += ('      // KC main loop multiple of 8x8\n      ' + inv_pair(rem, 8).replace('\n', '\n      ') + 'for (; k >= 8; k -= 8) {\n        ' +
             body_assert(rem, 8, 2, 'k >= 8').replace('\n', '\n        ') + parts8[k_i + 1])
partsR = body.split('      // KC remainder of 1..7\n      if (k != 0) {\n        assert(k >= 1 && k <= 7);\n')
assert len(partsR) == 3
body = partsR[0]
for k_i in range(2):
    rem = (k_i == 1)
    # state at the remainder: everything up to the last full group is done
    body += ('      // KC remainder of 1..7\n      if (k != 0) {\n        ' +
             body_assert(rem, 8, 2, '1 <= k && k <= 7').replace('\n', '\n        ') + 'assert(k >= 1 && k <= 7);\n' + partsR[k_i + 1])
# join assertion after the remainder block (before the extra_bytes advance)
EXTRA = '      out = (int8_t*) ((uintptr_t) out + extra_bytes);\n'
partsE = body.split(EXTRA)
assert len(partsE) == 3
body = partsE[0]
for k_i in range(2):
    rem = (k_i == 1)
    pure, res = kafter(rem)
    body += '      ' + A(pure, res).replace('\n', '\n      ') + EXTRA + partsE[k_i + 1]

# ---- where clauses of the byte loads, the 64-bit loads and the stores
body = re.sub(r'qcpo__mm256_loadu_si256\(&(v\d_0123), \(const __m256i\*\) (w\d)\);',
              lambda m: 'qcpo__mm256_loadu_si256(&%s, (const __m256i*) %s) /*@ where(bytes) b = wb, i = (size_t)%s - wb, n = Zlength(X), T = X */;' % (m.group(1), m.group(2), m.group(2)), body)
body = re.sub(r'unaligned_load_u64\((w\d)\)',
              lambda m: 'unaligned_load_u64(%s) /*@ where b = wb, i = (size_t)%s - wb, n = Zlength(X), T = X */' % (m.group(1), m.group(1)), body)
body = re.sub(r'safe_load_u64\((w\d), k\)',
              lambda m: 'safe_load_u64(%s, k) /*@ where b = wb, ii = (size_t)%s - wb, m = Zlength(X), T = X */' % (m.group(1), m.group(1)), body)

NEXT = 'ofs3(%s + 1, %s, %s)' % (GG, NB, BLK)
join_pure = ('0 <= n && n <= 7 && (nc - n) %% 8 == 0 && 1 <= g && g <= g@pre && %s && weights == wb + ofs3(%s, nc, kc) && '
             'w0 == w0 && out == ob + %s && b == bb + 4 * ofs3(hb, %s + 1, nc) && bias_flag(hb, (size_t)b) && %s') % (
    PARS, GG, NEXT, GG, BND)
join_res = '%s * %s * %s' % (WT, BS, obuf(NEXT))
body = sub1(body, '    weights = (const int8_t*)((uintptr_t) weights + nc * kc);\n',
            '    ' + A(join_pure, join_res).replace('\n', '\n    ') + 'weights = (const int8_t*)((uintptr_t) weights + nc * kc);\n')

# after the header: Assert before the K section (both copies)
AH = '      out += 8 * sizeof(uint32_t);\n'
partsH = body.split(AH)
assert len(partsH) == 3
body = partsH[0] + AH + '      ' + after_header(wmain, '8', '8').replace('\n', '\n      ') + partsH[1] + AH + '      ' + after_header(wrem, 'n', 'n').replace('\n', '\n      ') + partsH[2]

out = hdr + PRE + '/*@ include strategies "xt_x86.strategies" */\n' + safe + '\n' + body
(OUTDIR / 'header.txt').write_text(hdr)
Path(UNIT + '.raw').write_text(out)
subprocess.run(['gcc', '-x', 'c', '-E', '-P', '-CC', '-nostdinc', UNIT + '.raw', '-o', UNIT], check=True)
