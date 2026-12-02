#!/usr/bin/env python3
"""Development unit builder v3 (RVV; index based K loop, attempt 5 of the RVV target).
usage: u4_rvv.py <library dir> <lowered root> <vlen> <out.c>"""
import re
import sys
from pathlib import Path

LIB = Path(sys.argv[1]) / 'rvv'
LOW = Path(sys.argv[2])
vlen = int(sys.argv[3])
N = vlen // 8
low = (LOW / 'rvv/x8-packw-x8c8-gemm-goi-rvv.lowered.c').read_text()
hdr = (LIB / ('rvv_contracts_vlen%d.h' % vlen)).read_text() + '\n' + (LIB / ('rvv_sliced_contracts_vlen%d.h' % vlen)).read_text()

coq = '''
/*@ Import Coq Require Import PackwRef.PackwRef */
/*@ Import Coq Require Import PackwRef.PackwK */
/*@ Import Coq Require Import PackwRegs%d.Regs */
/*@ Extern Coq (win_ok : Z -> Z -> Z -> Z -> Prop)
               (out_pfx : Z -> Z -> list Z -> Assertion)
               (tail_out : Z -> Z -> list Z -> Assertion)
               (pack_k8 : Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z)
               (kout : Z -> Z -> list Z -> Assertion)
               (tail_row : Z -> list Z -> list Z) */
'''

coq = coq.replace('PackwRegs%d', 'PackwRegs%d' % vlen)


def fn(name):
    m = re.search(r'XNN_INLINE static [^\n]*\b%s\(' % name, low)
    start = m.start()
    end = low.index('\n}\n', start) + 3
    return low[start:end].replace('XNN_INLINE static ', '')


row = fn('xnn_x8c8_pack_row__rvv').replace('{\n', '''
/*@ With (b : Z) (n : Z) (X : list Z)
    Require 0 <= vl && vl <= %d && win_ok(b, n, (size_t)w, 8 * vl) && rv_sliced_disjoint(vl, 64, 8) &&
            UCharArray::full(b, n, X) * rv_sliced_undef((size_t)out, 64, vl, 8)
    Ensure UCharArray::full(b, n, X) *
           rv_sliced_full((size_t)out@pre, 64, vl@pre, 8, sublist((size_t)w@pre - b, (size_t)w@pre - b + 8 * vl@pre, X)) */
{
  /*@ Assert vl == vl@pre && w == w@pre && out == out@pre && 0 <= vl && vl <= %d && b <= (size_t)w && (size_t)w - b + 8 * vl <= n && rv_sliced_disjoint(vl, 64, 8) &&
        UCharArray::full(b, n, X) * rv_sliced_undef((size_t)out, 64, vl, 8) */
''' % (N, N), 1)

tail = fn('xnn_x8c8_pack_row_tail__rvv').replace('{\n', '''
/*@ With (b : Z) (n : Z) (X : list Z)
    Require 1 <= r && r <= 7 && win_ok(b, n, (size_t)w, r) &&
            UCharArray::full(b, n, X) * UCharArray::undef_full(out, 8)
    Ensure UCharArray::full(b, n, X) *
           tail_out((size_t)out@pre, 8, tail_row(r@pre, sublist((size_t)w@pre - b, (size_t)w@pre - b + r@pre, X))) */
{
  /*@ Assert r == r@pre && w == w@pre && out == out@pre && 1 <= r && r <= 7 && b <= (size_t)w && (size_t)w - b + r <= n &&
        UCharArray::full(b, n, X) * UCharArray::undef_full(out, 8) */
''', 1)

K = fn('xnn_x8c8_pack_k__rvv')
req_w = ' && '.join('b <= (size_t)w%d && (size_t)w%d - b + kc <= n' % (i, i) for i in range(8))
req_o = 'kc == kc'
OFFS = ', '.join('(size_t)w%d@pre - b' % i for i in range(8))
spec_k = '''
/*@ With (b : Z) (n : Z) (X : list Z) (vf : Z -> Z)
    Require vsl_ok(%d, vf) && 1 <= kc && 64 * ((kc + 7) / 8) < 65536 * 65536 * 65536 * 65536 && Zlength(X) == n &&
            %s &&
            %s &&
            UCharArray::full(b, n, X) * UCharArray::undef_full(out, 64 * ((kc + 7) / 8))
    Ensure __return == out@pre + 64 * ((kc@pre + 7) / 8) &&
           UCharArray::full(b, n, X) * kout(out@pre, 64 * ((kc@pre + 7) / 8), pack_k8(kc@pre, X, OFFS_HERE)) */
{
''' % (N, req_w, req_o)
K = K.replace('{\n', spec_k, 1)

KB = '64 * ((kc + 7) / 8)'
WEQ = ' && '.join('w%d == w%d@pre' % (i, i) for i in range(8)) + ' && out == out@pre && kc == kc@pre'
WEQ += ' && unsigned_last_nbits(8 * d, 64) == 8 * d && unsigned_last_nbits(64 * d, 64) == 64 * d'
WEQ += ' && 64 * ((kc + 7) / 8) < 65536 * 65536 * 65536 * 65536'
WEQ += ' && 1 <= kc && Zlength(X) == n && ' + req_w + ' && vsl_ok(%d, vf)' % N
inv = '''0 <= d && d <= kgroups && 64 * d < 65536 * 65536 * 65536 * 65536 && kgroups == (kc >> 3) && WEQ_HERE &&
        UCharArray::full(b, n, X) * out_pfx(out, 64 * d, sublist(0, 64 * d, pack_k8(kc, X, OFFS_HERE))) *
        UCharArray::undef_full(pointer_offset(out, 64 * d, signed char), %s - 64 * d)'''.replace('WEQ_HERE', WEQ) % KB
INV = '''  /*@ Assert %s */
  /*@ Inv %s */
  while (d != kgroups) {''' % (inv, inv)
assert '  while (d != kgroups) {' in K
K = K.replace('  while (d != kgroups) {', INV, 1)

slices = ' *\n          '.join(
    ('rv_sliced_undef(pointer_offset(out, 64 * d, signed char), 64, vl, 8)' if i == 0 else
     'rv_sliced_undef(pointer_offset(out, 64 * d + %d, signed char), 64, vl, 8)' % (8 * i)) for i in range(8))
WFACT = ' && '.join('win_ok(b, n, pointer_offset(w%d, 8 * d, signed char), 8 * vl)' % i for i in range(8))
SPLIT = '''    const size_t vl = __riscv_vsetvl_e8m1(kgroups - d)
    /*@ where vf = vf */;
    /*@ Assert rv_sliced_disjoint(vl, 64, 8) && WFACT_HERE && 1 <= vl && vl <= kgroups - d && vl <= %d && 0 <= d && d < kgroups && 64 * d < 65536 * 65536 * 65536 * 65536 && kgroups == (kc >> 3) && WEQ_HERE &&
          UCharArray::full(b, n, X) * out_pfx(out, 64 * d, sublist(0, 64 * d, pack_k8(kc, X, OFFS_HERE))) *
          %s *
          UCharArray::undef_full(pointer_offset(out, 64 * d + 64 * vl, signed char), %s - 64 * d - 64 * vl) */
'''.replace('WEQ_HERE', WEQ).replace('WFACT_HERE', WFACT) % (N, slices, KB)
a = '    const size_t vl = __riscv_vsetvl_e8m1(kgroups - d);\n'
assert a in K
K = K.replace(a, SPLIT, 1)

tslices = ' *\n          '.join('UCharArray::undef_full(pointer_offset(o, %d, signed char), 8)' % (8 * i) for i in range(8))
TAILSPLIT = '''  if (r != 0) {
    /*@ Assert 1 <= r && r <= 7 && r == (kc & 7) && kgroups == (kc >> 3) && o == out + 64 * kgroups && unsigned_last_nbits(8 * kgroups, 64) == 8 * kgroups && unsigned_last_nbits(64 * kgroups, 64) == 64 * kgroups && WEQ_HERE &&
          UCharArray::full(b, n, X) * out_pfx(out, 64 * kgroups, sublist(0, 64 * kgroups, pack_k8(kc, X, OFFS_HERE))) *
          %s */
'''.replace('WEQ_HERE', WEQ) % tslices
assert '  if (r != 0) {\n' in K
K = K.replace('  if (r != 0) {\n', TAILSPLIT, 1)

(Path(sys.argv[4]).parent / 'header.txt').write_text(hdr)
Path(sys.argv[4]).write_text((hdr + coq + '\n' + row + '\n' + tail + '\n' + K).replace('OFFS_HERE', OFFS))
