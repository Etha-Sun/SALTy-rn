#!/usr/bin/env python3
"""xcA_show.py <xcdir> <lemma> [nchars] : goals left after the generated (or manual) proof, Qed -> Show. Abort."""
import sys, os, json, subprocess
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.abspath(sys.argv[1]); lem = sys.argv[2]
man = json.load(open(os.path.join(d, 'xc_manifest.json')))
f = [x for x in man['files'] if x['lemma'] == lem][0]
t = open(os.path.join(d, f['file'])).read()
i = t.rindex(' Qed.')
t = t[:i] + ' Show. Abort.' + t[i + 5:]
out = os.path.join(d, 'T_show_%s.v' % lem)
open(out, 'w').write(t)
nss = sorted(set(ns for _, ns, _ in PK[f['pk']][1]))
qs = ['-Q', os.path.join(HERE, 'scratch', 'xc3'), 'X86Lib']
for ns in nss:
    qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', f['pk'], ns), ns]
r = subprocess.run(['timeout', '600', ENV] + FL + qs + [out], capture_output=True, text=True, cwd=d)
n = int(sys.argv[3]) if len(sys.argv) > 3 else 2500
print(r.stdout[:n], r.stderr[-1500:])
