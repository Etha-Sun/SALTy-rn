#!/usr/bin/env python3
"""xcA_one.py <file.v> <pk> [chars] : compile one file (libs from scratch/xc3), print output"""
import sys, os, json, subprocess
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
f = os.path.abspath(sys.argv[1]); pk = sys.argv[2]
nss = sorted(set(ns for _, ns, _ in PK[pk][1]))
qs = ['-Q', os.path.join(HERE, 'scratch', 'xc3'), 'X86Lib']
for ns in nss:
    qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', pk, ns), ns]
r = subprocess.run(['timeout', os.environ.get('XCA_TMO', '1400'), ENV] + FL + qs + [f], capture_output=True, text=True, cwd=os.path.dirname(f))
n = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
print('rc', r.returncode); print(r.stdout[:n]); print(r.stderr[-n:])
