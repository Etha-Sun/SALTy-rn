#!/usr/bin/env python3
"""Unit part 1 of the HVX package: library header, preamble, safe_load_u64 and the K helper xnn_x8c8_pack_k__hvx (annotated).
usage: gen_unit_hvx_k.py <library root> <lowered root> <out dir>   (called by gen_unit_hvx.py)"""
import re
import subprocess
import sys
from pathlib import Path

LIB = Path(sys.argv[1])
LOW = Path(sys.argv[2])
OUT = Path(sys.argv[3])
OUT.mkdir(parents=True, exist_ok=True)
low = (LOW / 'hvx/x8-packw-x8c8-gemm-goi-hvx.lowered.c').read_text()
hdr = ('#define VEKTO_COMMON_BYTES_UCHAR\n#define VEKTO_HVX_VSTU_BYTEPTR\n' + (LIB / 'hvx/hvx_contracts.h').read_text() + '\n' + (LIB / 'common/common_contracts.h').read_text() + '\n' +
       (LIB / 'common/common_contracts_v170.h').read_text() + '\n')
PRE = '''
/*@ Import Coq Require Import PackwRef.PackwRef */
/*@ Import Coq Require Import PackwRef.PackwK */
/*@ Import Coq Require Import PackwRef.PackwHvxB */
/*@ Import Coq Require Import PackwRef.PackwHvxBias */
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
               (kout : Z -> Z -> list Z -> Assertion)
               (bytes_ok : list Z -> Prop)
               (bwin_ok : Z -> Z -> Z -> Z -> Prop)
               (bpre : Z -> Z -> list Z -> Assertion)
               (bpost : Z -> Z -> list Z -> Assertion) */
#define NULL 0
#define XNN_LIKELY(x) (x)
#define XNN_UNLIKELY(x) (x)
#define XNN_UNPREDICTABLE(x) (x)
#define XNN_INLINE inline
#define assert(c) qcp_assert(c)
typedef unsigned long long uintptr_t;
typedef long long intptr_t;
void qcp_assert(int c)
/*@ Require c != 0 && emp
    Ensure emp */;
'''


def fn(name, text):
    m = re.search(r'XNN_INLINE static [^\n]*\b%s\(' % name, text)
    start = m.start()
    end = text.index('\n}\n', start) + 3
    return text[start:end].replace('XNN_INLINE static ', '')


# ---------------------------------------------------------------- safe_load_u64 (same contract and loop invariant as the x86 unit)
safe = fn('safe_load_u64', low).replace('{\n', '''
/*@ With (b : Z) (ii : Z) (m : Z) (T : list Z)
    Require 0 <= n && n <= 8 && address == pointer_offset(b, ii, unsigned char) && 0 <= ii && ii + n <= m && Zlength(T) == m && UCharArray::full(b, m, T)
    Ensure __return == le_word(T, ii, n@pre) && UCharArray::full(b, m, T) */
{
''', 1)
SAFE_ASSERT = ('%s && 0 <= n && n <= 8 && n == n@pre && address == address@pre && bytes == address@pre && address@pre == pointer_offset(b, ii, unsigned char) && 0 <= ii && ii + n <= m && Zlength(T) == m && %s &&\n'
               '        out_pfx(b, ii, sublist(0, ii, T)) * UCharArray::full(address, n, sublist(ii, ii + n, T)) * out_rest(pointer_offset(b, ii + n, unsigned char), m - ii - n, sublist(ii + n, m, T))')
safe = safe.replace('  for (size_t i = 0; i < n; ++i) {', '''  /*@ Assert %s */
  /*@ Inv %s */
  for (size_t i = 0; i < n; ++i) {''' % (SAFE_ASSERT % ('0 <= 0', 'value == 0'), SAFE_ASSERT % ('0 <= i && i <= n', 'value == le_word(sublist(ii, ii + n, T), 0, i)')), 1)

# ---------------------------------------------------------------- the K helper
K = fn('xnn_x8c8_pack_k__hvx', low)
KB = '(64 * ((kc + 7) / 8))'
TWO64 = '65536 * 65536 * 65536 * 65536'
OFFS = ', '.join('(size_t)w%d@pre - b' % i for i in range(8))
REQW = ' && '.join('b <= (size_t)w%d && (size_t)w%d - b + kc <= n' % (i, i) for i in range(8))
REQW_PRE = ' && '.join('b <= (size_t)w%d@pre && (size_t)w%d@pre - b + kc <= n' % (i, i) for i in range(8))
SPEC = '''
/*@ With (b : Z) (n : Z) (X : list Z) (ob : Z)
    Require 1 <= kc && %s < %s && Zlength(X) == n && %s && out == ob &&
            UCharArray::full(b, n, X) * UCharArray::undef_full(ob, %s)
    Ensure __return == ob + %s &&
           UCharArray::full(b, n, X) * kout(ob, %s, pack_k8(kc@pre, X, %s)) */
{
''' % (KB, TWO64, REQW, KB, KB.replace('kc', 'kc@pre'), KB.replace('kc', 'kc@pre'), OFFS)
K = K.replace('{\n', SPEC, 1)
C = '(kc - k)'
WS = ' && '.join('(size_t)w%d == (size_t)w%d@pre + %s' % (i, i, C) for i in range(8))
BASEP = '1 <= kc && %s < %s && kc == kc@pre && Zlength(X) == n && bytes_ok(X) && %s' % (KB, TWO64, REQW_PRE)


def state(step):
    pure = BASEP + ' && 0 <= k && k <= kc && %s %% %d == 0 && out == ob + 8 * %s && %s' % (C, step, C, WS)
    und = 'UCharArray::undef_full(pointer_offset(ob + 8 * %s, 0, signed char), %s - 8 * %s)' % (C, KB, C)
    res = 'UCharArray::full(b, n, X) * out_pfx(ob, 8 * %s, sublist(0, 8 * %s, pack_k8(kc, X, %s))) * %s' % (C, C, OFFS, und)
    return pure, res


def inv_pair(step, assert_char=False):
    p, r = state(step)
    ra = r.replace('UCharArray::full(b, n, X)', 'CharArray::full(b, n, hvx_store_s8(X))') if assert_char else r
    return '/*@ Assert %s &&\n        %s */\n/*@ Inv %s &&\n        %s */\n' % (p, ra, p, ra)


def sub1(text, a, b):
    assert text.count(a) >= 1, a
    return text.replace(a, b, 1)


# loop 1: 128 per iteration
K = sub1(K, '  for (; k >= 128; k -= 128) {\n', '  ' + inv_pair(128, True).replace('\n', '\n  ') + 'for (; k >= 128; k -= 128) {\n    #BODY128\n')
SL128 = ' * '.join('CharArray::undef_full(pointer_offset(ob + 8 * %s, %d, signed char), 128)' % (C, o) for o in (0, 128, 256, 384, 512, 640, 768, 896))
p, r = state(128)
r_body = r.replace('UCharArray::full(b, n, X)', 'CharArray::full(b, n, hvx_store_s8(X))').replace(
    'UCharArray::undef_full(pointer_offset(ob + 8 * %s, 0, signed char), %s - 8 * %s)' % (C, KB, C), SL128 + ' * UCharArray::undef_full(pointer_offset(ob + 8 * %s, 1024, signed char), %s - 8 * %s - 1024)' % (C, KB, C))
K = sub1(K, '#BODY128', '/*@ Assert %s && 128 <= k &&\n        %s */' % (p, r_body))
# loop 2: 8 per iteration
K = sub1(K, '  for (; k >= 8; k -= 8) {\n', '  ' + inv_pair(8).replace('\n', '\n  ') + 'for (; k >= 8; k -= 8) {\n    #BODY8\n')
SL8 = ' * '.join('UCharArray::undef_full(pointer_offset(ob + 8 * %s, %d, signed char), 8)' % (C, 8 * i) for i in range(8))
p, r = state(8)
r_body = r.replace('UCharArray::undef_full(pointer_offset(ob + 8 * %s, 0, signed char), %s - 8 * %s)' % (C, KB, C), SL8 + ' * UCharArray::undef_full(pointer_offset(ob + 8 * %s, 64, signed char), %s - 8 * %s - 64)' % (C, KB, C))
K = sub1(K, '#BODY8', '/*@ Assert %s && 8 <= k &&\n        %s */' % (p, r_body))
# remainder
K = sub1(K, '  if (k != 0) {\n', '  if (k != 0) {\n    /*@ Assert %s && 1 <= k && k <= 7 &&\n        %s */\n' % (p, r_body))
# where clauses of the 128-byte loads (signed byte view of the weights)
K = re.sub(r'qcp_p_load_HVX_UVector_int8_t\((&v\d), (w\d)\);', lambda m: 'qcp_p_load_HVX_UVector_int8_t(%s, %s) /*@ where b = b, n = n, idx = (size_t)%s - b, L = hvx_store_s8(X) */;' % (m.group(1), m.group(2), m.group(2)), K)
# where clauses of the 64-bit loads
K = re.sub(r'unaligned_load_u64\((w\d)\)', lambda m: 'unaligned_load_u64(%s) /*@ where b = b, i = (size_t)%s - b, n = n, T = X */' % (m.group(1), m.group(1)), K)
K = re.sub(r'safe_load_u64\((w\d), k\)', lambda m: 'safe_load_u64(%s, k) /*@ where b = b, ii = (size_t)%s - b, m = n, T = X */' % (m.group(1), m.group(1)), K)

text = hdr + PRE + '\n' + safe + '\n' + K
(OUT / 'unit.c.raw').write_text(text)
(OUT / 'header.txt').write_text(hdr)
subprocess.run(['gcc', '-x', 'c', '-E', '-P', '-CC', '-nostdinc', '-I', str(LIB / 'hvx'), str(OUT / 'unit.c.raw'), '-o', str(OUT / 'unit.c')], check=True)
print(OUT / 'unit.c')
