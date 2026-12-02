#!/usr/bin/env python3
"""Build the QCP unit of the AVX2 kernel from the rule tool's output (proof/lowered/x86/*.normalized.c).

usage: gen_avx_unit.py <pkg dir> <normalized.c> <outdir>

Writes outdir/{unit.c, inc/...}.  unit.c = QCP prelude (Coq imports, Extern list, strategies) + the tool output, with
  - the `//` comment lines removed (licence header; same tokens),
  - the function contract inserted between the signature and the body; it is the AVX2 contract of proof/bridge/bridge.c,
    extracted verbatim, so the unit's contract and the contract the comparator proof assumes are the same text,
  - the loop invariant (annot/inv.txt) inserted before each of the two `for` loops.
No statement of the program is added, removed or reordered; every anchor must match exactly once (else the generator stops).
"""
import os
import re
import shutil
import sys


def once(text, pat, repl, flags=0):
    n = len(re.findall(pat, text, flags))
    if n != 1:
        sys.exit('gen_avx_unit: anchor %r matched %d times (expected 1)' % (pat, n))
    return re.sub(pat, repl, text, flags=flags)


def avx_contract(pkg):
    b = open(os.path.join(pkg, 'proof/bridge/bridge.c')).read()
    m = re.search(r'void xnn_qs8_vprelu_ukernel__avx2_u16\(.*?\)\n(/\*@ With.*?\*/);', b, re.S)
    if not m:
        sys.exit('gen_avx_unit: AVX2 contract not found in bridge.c')
    return m.group(1)


PRELUDE = '''/*@ Import Coq Require Import PreluSpec.PreluSpec */
/*@ Import Coq Require Import PreluSpec.AvxChar */
/*@ Import Coq Require Import PreluAvxU.Model */
/*@ Import Coq Require Import X86Contracts.X86Lists */
%s/*@ include strategies "avx_char.strategies" */
'''

SZ = {'__m128i': 4, '__m256i': 8, '__m256': 8}
BIN = {'sub_epi32': 'x86_sub_epi32_list', 'mullo_epi32': 'x86_mullo_epi32_list', 'cmpgt_epi32': 'x86_cmpgt_epi32_list',
       'mul_ps': 'x86_mul_ps_list', 'add_ps': 'x86_add_ps_list', 'min_ps': 'x86_min_ps_list', 'max_ps': 'x86_max_ps_list',
       'blendv_epi8': 'x86_blendv_epi8_list', 'blendv_ps': 'x86_blendv_ps_list', 'cvtepi32_ps': 'x86_cvtepi32_ps_list',
       'castsi256_ps': 'x86_cast256_list', 'castps_si256': 'x86_cast256_list', 'setzero_si256': 'x86_setzero_list',
       'castsi256_si128': 'x86_castsi256_si128_list', 'extracti128_si256': 'x86_extracti128_list',
       'cvtepi8_epi32': 'x86_cvtepi8_epi32_list', 'packs_epi32': 'x86_packs_epi32_list', 'packs_epi16': 'x86_packs_epi16_list'}


def cut_text(inv, region, ia, oa, extra):
    """Assert = the loop-invariant state with the locals of `region` re-bound to fresh logic variables, each tied to
    its defining expression by a pure equality (annotation only; cuts the closed-form term growth of QCP)."""
    consts = dict(re.findall(r'UIntArray::full\((\w+)\.s, 8, (.*?)\) \*', inv + ' *'))
    consts['vmagic_bias_less_output_zero_point'] = 'x86_set1_epi32_list(1262485504 - zpo)'
    size, eqs, order = {}, [], []

    def ref(a):
        a = a.strip().lstrip('&')
        return consts[a] if a in consts else 'X_' + a
    for st in re.findall(r'[^;{}]+;', re.sub(r'/\*.*?\*/', '', region, flags=re.S)):
        st = ' '.join(st.split())[:-1]
        m = re.match(r'(__m128i|__m256i|__m256) (\w+)$', st)
        if m:
            size[m.group(2)] = SZ[m.group(1)]
            order.append(m.group(2))
            continue
        m = re.match(r'qcpo__mm(?:256)?_(loadu_si64|loadu_si128)\(&(\w+), \(const __m128i\*\) \(?(input_[ab])(?: \+ (\d+))?\)?\)$', st)
        if m:
            n = 8 if m.group(1) == 'loadu_si64' else 16
            arr = 'A' if m.group(3) == 'input_a' else 'B'
            off = int(m.group(4) or 0)
            eqs.append('X_%s == x86_%s_list(sublist(k + %d, k + %d, %s))' % (m.group(2), m.group(1), off, off + n, arr))
            continue
        m = re.match(r'qcp_copy___m128i\(&(\w+), &(\w+)\)$', st)
        if m:
            eqs.append('X_%s == X_%s' % (m.group(1), m.group(2)))
            continue
        m = re.match(r'qcpo__mm(?:256)?_(\w+)\(&(\w+)(?:, (.*))?\)$', st)
        if m and m.group(1) in BIN:
            raw = [x for x in (m.group(3) or '').split(', ') if x]
            args = [ref(x) for x in raw if not x[0].isdigit()]
            imm = [x for x in raw if x[0].isdigit()]
            call = BIN[m.group(1)] + ('(%s)' % ', '.join(args + imm) if args + imm else '')
            eqs.append('X_%s == %s' % (m.group(2), call))
            continue
        if st.startswith(('input_', 'output', 'assert')):
            continue
        sys.exit('gen_avx_unit: cut generator does not know statement %r' % st)
    t = inv.rstrip()
    t = re.sub(r'^/\*@ Inv exists k,', '/*@ Assert exists k ' + ' '.join('X_' + v for v in order) + ',', t)
    t = t.replace('input_a == input_a@pre + k', 'input_a == input_a@pre + k + %d' % ia)
    t = t.replace('input_b == input_b@pre + k', 'input_b == input_b@pre + k + %d' % ia)
    t = t.replace('output == output@pre + k', 'output == output@pre + k + %d' % oa)
    t = t.replace(' 0 <= batch &&', ' ' + extra + ' && ' + ' && '.join(eqs) + ' &&', 1)
    assert t.endswith('*/')
    t = t[:-2].rstrip() + ' *\n    ' + ' * '.join('UIntArray::full(%s.s, %d, X_%s)' % (v, size[v], v) for v in order) + ' */'
    return t


L1 = r'for \(; batch >= 16 \* sizeof\(int8_t\); batch -= 16 \* sizeof\(int8_t\)\) \{'
L2 = r'for \(; batch >= 8 \* sizeof\(int8_t\); batch -= 8 \* sizeof\(int8_t\)\) \{'
TAIL_FACTS = '0 < batch && batch <= 7 && (' + ' || '.join(
    '(batch == %d && (batch & 4) == %d && (batch & 2) == %d && (batch & 1) == %d)' % (v, v & 4, v & 2, v & 1) for v in range(1, 8)) + ')'
# pure facts of the contract (QCP adds them to a loop invariant itself, not to an Assert): restated in the loop cuts so that the
# cut -> invariant entailment can use them
CUT_FACTS = ('input_a@pre != 0 && input_b@pre != 0 && output@pre != 0 && int8_list(W) && '
             '-2147483648 <= mn - zpo && mn - zpo <= 2147483647 && -2147483648 <= mx - zpo && mx - zpo <= 2147483647 && '
             '-2147483648 <= 1262485504 - zpo && 1262485504 - zpo <= 2147483647')
CUTS = [
    # (region start, insert after, input advance, output advance, extra pure fact)
    (L1, r'input_b \+= 16;', 16, 0, '16 <= batch && ' + CUT_FACTS),
    (L1, r'qcpo__mm256_blendv_epi8\(&vacc1, &va1_sub, &qcpv_h8, &vcompare1\);', 16, 0, '16 <= batch && ' + CUT_FACTS),
    (L1, r'qcpo__mm256_sub_epi32\(&vout1, &qcpv_h16, &vmagic_bias_less_output_zero_point\);', 16, 0, '16 <= batch && ' + CUT_FACTS),
    (L2, r'input_b\+=8;', 8, 0, '8 <= batch && ' + CUT_FACTS),
    (r'if XNN_UNLIKELY\(batch != 0\) \{', r'qcpo__mm256_sub_epi32\(&vout, &qcpv_h32, &vmagic_bias_less_output_zero_point\);', 0, 0,
     TAIL_FACTS),
]


def add_cuts(t, inv):
    for start, after, ia, oa, extra in CUTS:
        i = list(re.finditer(start, t))
        if len(i) != 1:
            sys.exit('gen_avx_unit: cut start %r matched %d times' % (start, len(i)))
        i = i[0].end()
        m = re.compile(after).search(t, i)
        if not m:
            sys.exit('gen_avx_unit: cut anchor %r not found' % after)
        txt = cut_text(inv, t[i:m.end()], ia, oa, extra)
        t = t[:m.end()] + '\n' + txt + '\n' + t[m.end():]
    return t


def generate(pkg, norm, out):
    shutil.rmtree(out, ignore_errors=True)
    os.makedirs(out + '/inc')
    inc = os.path.join(pkg, 'proof/units/avx2/include')
    for f in os.listdir(inc):
        p = os.path.join(inc, f)
        (shutil.copytree if os.path.isdir(p) else shutil.copy)(p, os.path.join(out, 'inc', f))
    for f in ('x86_types.h', 'x86_decls.h'):
        shutil.copy(os.path.join(pkg, 'contracts/x86', f), out + '/inc/' + f)
    ext = open(os.path.join(pkg, 'contracts/x86/x86_extern.h')).read()
    ext = once(ext.split('\n', 1)[1], r'^/\*@ Extern Coq \(',
               '/*@ Extern Coq (Z_to_fp32 : Z -> fp32)\n               (int8_list : list Z -> Prop)\n'
               '               (prelu_list : Z -> Z -> Z -> fp32 -> fp32 -> Z -> Z -> list Z -> list Z -> list Z)\n               (', re.M)
    t = open(norm).read()
    t = re.sub(r'^\s*//.*\n', '', t, flags=re.M)
    inv = open(os.path.join(pkg, 'proof/units/avx2/annot/inv.txt')).read().rstrip('\n')
    t = once(t, r'XNN_OOB_READS\s*\{', lambda m: 'XNN_OOB_READS\n' + avx_contract(pkg) + '\n{')
    t = once(t, r'(\n)([ \t]*for \(; batch >= 16 \* sizeof\(int8_t\);)', lambda m: m.group(1) + inv + '\n' + m.group(2))
    t = once(t, r'(\n)([ \t]*for \(; batch >= 8 \* sizeof\(int8_t\);)', lambda m: m.group(1) + inv + '\n' + m.group(2))
    if os.environ.get('VEKTO_CUTS', '1') != '0':
        t = add_cuts(t, inv)
    open(os.path.join(out, 'unit.c'), 'w').write(PRELUDE % ext + t)


if __name__ == '__main__':
    generate(*sys.argv[1:4])
