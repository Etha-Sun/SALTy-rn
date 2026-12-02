#!/usr/bin/env python3
"""Build the QCP unit of the x86 kernel from the rule tool's output (proof/lowered/avx/*.normalized.c).

usage: gen_x86_unit.py <normalized.c> <contracts/avx dir> <annot dir> <outdir>

Writes outdir/{frontend.h,decls.h,kernel.c}.  kernel.c is the tool output with
  - the #include lines replaced by the QCP prelude (frontend.h: types, macros, Extern Coq list; decls.h: contracts),
  - the specification annotations inserted at fixed anchors (function contract, the two loop invariants, the
    Assert before the tail, `where` instantiations of the two With-variables the QCP solver does not infer),
  - scientific-notation float literals (e-6f) written in positional decimal (the same real number; QCP has no
    exponent syntax).
No statement of the program is added, removed or reordered; every anchor must match exactly once (else the generator stops).
"""
import os, re, sys
from decimal import Decimal


def once(text, pat, repl, flags=0):
    n = len(re.findall(pat, text, flags))
    if n != 1:
        sys.exit('gen_x86_unit: anchor %r matched %d times (expected 1)' % (pat, n))
    return re.sub(pat, lambda m: repl(m) if callable(repl) else repl, text, flags=flags)


def positional(m):
    d = Decimal(m.group(1) + 'e' + m.group(2))
    s = format(d, 'f')
    if '.' not in s:
        s += '.0'
    return s + 'f'


def generate(norm, cdir, adir, out):
    os.makedirs(out, exist_ok=True)
    ann = {k: open(os.path.join(adir, k + '.txt')).read().rstrip('\n') for k in ('contract', 'inv', 'assert')}
    for f in ('frontend.h', 'decls.h'):
        open(os.path.join(out, f), 'w').write(open(os.path.join(cdir, f + '.in')).read())
    t = open(norm).read()
    t = re.sub(r'^\s*//.*\n', '', t, flags=re.M)
    t = re.sub(r'^\s*#include.*\n', '', t, flags=re.M)
    t = '#include "frontend.h"\n#include "decls.h"\n' + t
    # function contract: between the closing parenthesis of the signature and the opening brace
    t = once(t, r'(const struct xnn_f32_default_params\* restrict params\))\s*\{', lambda m: m.group(1) + '\n' + ann['contract'] + '\n{')
    t = once(t, r'(\n)(\s*for \(; batch >= 16 \* sizeof\(float\);)', lambda m: m.group(1) + '  ' + ann['inv'] + '\n' + m.group(2))
    t = once(t, r'(\n)(\s*for \(; batch >= 8 \* sizeof\(float\);)', lambda m: m.group(1) + '  ' + ann['inv'] + '\n' + m.group(2))
    t = once(t, r'(\n)(\s*if XNN_UNLIKELY\(batch != 0\))', lambda m: m.group(1) + '  ' + ann['assert'] + '\n' + m.group(2))
    t = once(t, r'(qcpo__mm256_loadu_si256\(&vmask, [^;]*\))(;)', lambda m: m.group(1) + ' /*@ where i = 7 - (batch >> 2) */' + m.group(2))
    t = once(t, r'(qcpo__mm256_maskload_ps\(&vx, input, &vmask\))(;)', lambda m: m.group(1) + ' /*@ where k = batch >> 2 */' + m.group(2))
    t = re.sub(r'(-?\d+\.\d+)e([+-]?\d+)f', positional, t)
    open(os.path.join(out, 'kernel.c'), 'w').write(t)


if __name__ == '__main__':
    generate(*sys.argv[1:5])
