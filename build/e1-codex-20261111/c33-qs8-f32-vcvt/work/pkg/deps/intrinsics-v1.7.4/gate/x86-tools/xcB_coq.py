#!/usr/bin/env python3
"""xcB_coq.py <file.v> [pk] : compile an experiment file (logical path X86Lib -> scratch/xcB, package namespaces of pk) and print output"""
import sys, os, json, subprocess
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.join(HERE, 'scratch/xcB')
f = os.path.abspath(sys.argv[1])
qs = ['-Q', d, 'X86Lib']
if len(sys.argv) > 2:
    for ns in sorted(set(ns for _, ns, _ in PK[sys.argv[2]][1])):
        qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', sys.argv[2], ns), ns]
r = subprocess.run(['timeout', '-s', 'KILL', '1500', 'prlimit', '--as=34359738368', ENV] + FL + qs + [f], capture_output=True, text=True, cwd=d)
print(r.stdout[-6000:], r.stderr[-3000:], 'rc=%d' % r.returncode)
