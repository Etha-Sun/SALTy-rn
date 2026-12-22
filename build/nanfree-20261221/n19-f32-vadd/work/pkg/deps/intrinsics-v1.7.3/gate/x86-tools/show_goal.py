#!/usr/bin/env python3
"""show_goal.py <xcdir> <pkg> <lemma-id>: print the open goals left after the generated proof (Qed replaced by Show. Abort.)"""
import sys, os, json, subprocess
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.abspath(sys.argv[1]); pk = sys.argv[2]; lem = sys.argv[3]
t = open(os.path.join(d, 'XCL_%s.v' % lem)).read()
if len(sys.argv) > 5:
    t = t.replace('xfin', sys.argv[5])
i = t.rindex(' Qed.')
t = t[:i] + ' Show. Abort.' + t[i + 5:]
open(os.path.join(d, 'T_show.v'), 'w').write(t)
nss = sorted(set(ns for _, ns, _ in PK[pk][1]))
qs = ['-Q', d, 'X86Lib']
for ns in nss:
    qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', pk, ns), ns]
r = subprocess.run([ENV] + FL + qs + [os.path.join(d, 'T_show.v')], capture_output=True, text=True, cwd=d)
print(r.stdout[-int(sys.argv[4]) if len(sys.argv) > 4 else -2500:], r.stderr[-1500:])
