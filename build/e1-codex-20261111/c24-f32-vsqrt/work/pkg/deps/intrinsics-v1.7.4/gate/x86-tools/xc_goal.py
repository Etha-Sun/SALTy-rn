#!/usr/bin/env python3
"""xc_goal.py <xcdir> <lemma> [nchars] [replacement-for-xclose]: print the open goal(s) left after the generated proof of <lemma>
(the first ' Qed.' is replaced by ' Show. Abort.'); the optional 4th argument replaces the closing tactic 'xclose'."""
import sys, os, json, subprocess
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.abspath(sys.argv[1]); lem = sys.argv[2]
n = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
man = json.load(open(os.path.join(d, 'xc_manifest.json')))
f = [x for x in man['files'] if x['lemma'] == lem][0]
t = open(os.path.join(d, f['file'])).read()
if len(sys.argv) > 4:
    t = t.replace('xclose', sys.argv[4])
i = t.index(' Qed.')
t = t[:i] + ' Show. Abort.' + t[i + 5:]
open(os.path.join(d, 'T_show.v'), 'w').write(t)
nss = sorted(set(ns for _, ns, _ in PK[f['pk']][1]))
qs = ['-Q', d, 'X86Lib']
for ns in nss:
    qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', f['pk'], ns), ns]
r = subprocess.run(['timeout', '-s', 'KILL', '200', 'prlimit', '--as=34359738368', ENV] + FL + qs + [os.path.join(d, 'T_show.v')], capture_output=True, text=True, cwd=d)
out = r.stdout + r.stderr
# drop the hypotheses section to save space
lines = out.split('\n')
keep = [l for l in lines if not (l.startswith('  H') or (l.startswith('  a') and ' : ' in l and len(l) < 40))]
print('\n'.join(keep)[-n:])
