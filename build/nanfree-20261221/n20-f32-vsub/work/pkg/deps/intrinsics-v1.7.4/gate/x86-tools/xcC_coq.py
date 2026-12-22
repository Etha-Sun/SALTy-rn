#!/usr/bin/env python3
"""xcC_coq.py <file.v> [pk] [tail-chars] : compile one file with the xc3 library (+ the package's orig libs if pk given), timeout 1500"""
import sys, os, json, subprocess, time
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
f = os.path.abspath(sys.argv[1])
pk = sys.argv[2] if len(sys.argv) > 2 and sys.argv[2] != '-' else None
tail = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
qs = ['-Q', os.path.join(HERE, 'scratch', 'xc3'), 'X86Lib']
if pk:
    for ns in sorted(set(ns for _, ns, _ in PK[pk][1])):
        qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', pk, ns), ns]
t = time.time()
r = subprocess.run(['timeout', '1500', ENV] + FL + qs + [f], capture_output=True, text=True, cwd=os.path.dirname(f))
print('rc', r.returncode, '%.0fs' % (time.time() - t))
print((r.stdout + r.stderr)[-tail:])
