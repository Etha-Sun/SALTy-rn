#!/usr/bin/env python3
"""xcC_mk.py [lemma...] : (re)write lib/x86/xcheck/manual/<lemma>.v for the lemmas of sub-task C, then regenerate scratch/xcC.
manual file = (blocks) + verbatim generated statement (taken from scratch/xc3/XCL_<lemma>.v) + proof.  Blocks live in scratch/xcC/*.v
(fo_block.v, fo_block2.v = float-order library; others per lemma); they are embedded verbatim so that each manual file is self-contained."""
import sys, os, re, subprocess
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from xcC_specs import SPECS
MAN = os.path.join(HERE, 'lib', 'x86', 'xcheck', 'manual')
X = os.path.join(HERE, 'scratch', 'xcC')
want = sys.argv[1:] or sorted(SPECS)
for lem in want:
    blocks, proof = SPECS[lem]
    gen = open(os.path.join(HERE, 'scratch', 'xc3', 'XCL_%s.v' % lem)).read()
    m = re.search(r'^Lemma %s : .*\.$' % re.escape(lem), gen, flags=re.M)
    assert m, lem
    stmt = m.group(0)
    body = ''
    for b in blocks:
        body += open(os.path.join(X, b)).read().rstrip('\n') + '\n\n'
    body += stmt + '\n' + proof.strip('\n') + '\n'
    open(os.path.join(MAN, lem + '.v'), 'w').write(body)
    print('wrote', lem)
r = subprocess.run([sys.executable, os.path.join(HERE, 'lib', 'x86', 'xcheck', 'xcheck_gen.py'), os.path.join(HERE, 'inventory.json'), X], capture_output=True, text=True)
print(r.stdout[:200], r.stderr[-500:], 'gen rc', r.returncode)
