#!/usr/bin/env python3
"""cc_xc.py <xcdir> <pkg>... : compile XC_<pkg>.v (package namespaces from scratch/orig/<pkg>/<ns>, library from <xcdir>)."""
import sys, os, json, subprocess
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.abspath(sys.argv[1])


def one(pk):
    nss = sorted(set(ns for _, ns, _ in PK[pk][1]))
    qs = ['-Q', d, 'X86Lib']
    for ns in nss:
        qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', pk, ns), ns]
    f = 'XC_%s.v' % pk
    log = open(os.path.join(d, f + '.log'), 'w')
    r = subprocess.run([ENV] + FL + qs + [os.path.join(d, f)], stdout=log, stderr=subprocess.STDOUT, timeout=3000, cwd=d)
    return pk, r.returncode


with ThreadPoolExecutor(12) as ex:
    for r in ex.map(one, sys.argv[2:]):
        print(*r)
