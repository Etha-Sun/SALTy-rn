#!/usr/bin/env python3
"""xcB_goal.py <pk> <lemma> : print the goal remaining after the generated proof, into scratch/xcB/goal_<lemma>.txt (full)"""
import sys, os, json, subprocess
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.join(HERE, 'scratch/xcB'); pk = sys.argv[1]; lem = sys.argv[2]
t = open(os.path.join(d, 'XCL_%s.v' % lem)).read()
i = t.rindex(' Qed.')
t = t[:i] + ' Show. Abort.' + t[i + 5:]
fn = 'T_show_%s.v' % lem
open(os.path.join(d, fn), 'w').write(t)
nss = sorted(set(ns for _, ns, _ in PK[pk][1]))
qs = ['-Q', d, 'X86Lib']
for ns in nss:
    qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', pk, ns), ns]
r = subprocess.run(['timeout', '600', ENV] + FL + qs + [os.path.join(d, fn)], capture_output=True, text=True, cwd=d)
open(os.path.join(d, 'goal_%s.txt' % lem), 'w').write(r.stdout + '\n----\n' + r.stderr)
print(len(r.stdout), r.returncode)
