#!/usr/bin/env python3
"""xcB_mk.py <lemma>... : build lib/x86/xcheck/manual/xc_<lemma>.v from scratch/xcB/tmpl/<lemma>.v.in
placeholders: @STMT@ (generated Lemma statement, verbatim), @UNF@ (the generated unfold list of the pristine proof),
@FPPROOF@ (proof body of fp32_of_Z_normalize copied from W16 FpCompute.v)."""
import sys, os, re
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FP = os.path.join(HERE, '..', '..', 'w16-e3-qs8f32cvt/work/pkg-v3/proof/bridge/lanes/FpCompute.v')
def fpproof():
    t = open(FP).read()
    i = t.index('Proof.\n', t.index('Lemma fp32_of_Z_normalize')) + len('Proof.\n')
    j = t.index('\nQed.', i)
    return t[i:j]
for w in sys.argv[1:]:
    g = open(os.path.join(HERE, 'scratch/xcB/pristine', 'XCL_xc_%s.v' % w)).read()
    i = g.index('Lemma ')
    stmt = g[i:].split('\n')[0]
    proof = g[i:].split('\n')[1]
    m = re.search(r'delta \[(.*?)\]', proof)
    unf = m.group(1) if m else ''
    t = open(os.path.join(HERE, 'scratch/xcB/tmpl', '%s.v.in' % w)).read()
    t = t.replace('@STMT@', stmt).replace('@UNF@', unf)
    if '@FPPROOF@' in t: t = t.replace('@FPPROOF@', fpproof())
    open(os.path.join(HERE, 'lib/x86/xcheck/manual', 'xc_%s.v' % w), 'w').write(t)
    print('wrote', w)
