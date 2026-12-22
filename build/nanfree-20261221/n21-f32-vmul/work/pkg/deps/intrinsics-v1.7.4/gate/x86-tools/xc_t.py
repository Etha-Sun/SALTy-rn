#!/usr/bin/env python3
"""xc_t.py <xcdir> <PKG> <file.v> [nchars]: compile one scratch file with the package's lane library namespaces; print the output (tail)."""
import sys, os, json, subprocess
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.abspath(sys.argv[1]); pk = sys.argv[2]; f = os.path.abspath(sys.argv[3])
n = int(sys.argv[4]) if len(sys.argv) > 4 else 3000
nss = sorted(set(ns for _, ns, _ in PK[pk][1]))
qs = ['-Q', d, 'X86Lib']
for ns in nss:
    qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', pk, ns), ns]
r = subprocess.run(['timeout', '-s', 'KILL', '900', 'prlimit', '--as=34359738368', ENV] + FL + qs + [f], capture_output=True, text=True, cwd=d)
print('rc=%d' % r.returncode)
print((r.stdout + r.stderr)[-n:])
