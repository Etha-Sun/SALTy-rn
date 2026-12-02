#!/usr/bin/env python3
"""xcC_show.py <lemma> <pk> [tail] [tactic-tail]: copy scratch/xcC/XCL_<lemma>.v to S_<lemma>.v, replace the final 'xclose. Qed.' by
'<tactic-tail> Show. Abort.' (default 'xsimpl.') and compile it (libs scratch/xc3 + package libs); print the goal."""
import sys, os, subprocess
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
lem, pk = sys.argv[1], sys.argv[2]
tail = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
tac = sys.argv[4] if len(sys.argv) > 4 else 'xsimpl.'
d = os.path.join(HERE, 'scratch', 'xcC')
t = open(os.path.join(d, 'XCL_%s.v' % lem)).read()
i = t.rindex('xclose. Qed.')
t = t[:i] + tac + ' Show. Abort.' + t[i + len('xclose. Qed.'):]
f = os.path.join(d, 'S_%s.v' % lem)
open(f, 'w').write(t)
subprocess.run([sys.executable, os.path.join(HERE, 'tools', 'xcC_coq.py'), f, pk, str(tail)])
