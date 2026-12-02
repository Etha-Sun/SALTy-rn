#!/usr/bin/env python3
"""xcB_assump.py <lemma>... : compile scratch/xcB/XCL_xc_<lemma>.v plus `Print Assumptions` and print the axioms report"""
import sys, os, json, subprocess, re
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.join(HERE, 'scratch', 'xcB')
man = json.load(open(os.path.join(d, 'xc_manifest.json')))
files = [f for f in man['files'] if any(f['lemma'] == 'xc_' + w for w in sys.argv[1:])]


def one(f):
    t = open(os.path.join(d, f['file'])).read() + '\nPrint Assumptions %s.\n' % f['lemma']
    fn = 'T_assump_%s.v' % f['lemma']
    open(os.path.join(d, fn), 'w').write(t)
    qs = ['-Q', d, 'X86Lib']
    for ns in sorted(set(ns for _, ns, _ in PK[f['pk']][1])):
        qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', f['pk'], ns), ns]
    r = subprocess.run(['timeout', '-s', 'KILL', '1500', ENV] + FL + qs + [os.path.join(d, fn)], capture_output=True, text=True, cwd=d)
    out = r.stdout[r.stdout.find('Closed') if 'Closed' in r.stdout else 0:]
    return f['lemma'], r.returncode, re.sub(r'\s+', ' ', out)[:400]


with ThreadPoolExecutor(8) as ex:
    for l, rc, out in ex.map(one, files):
        print(l, 'rc=%d' % rc, out)
