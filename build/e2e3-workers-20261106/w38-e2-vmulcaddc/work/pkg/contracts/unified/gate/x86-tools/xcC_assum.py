#!/usr/bin/env python3
"""xcC_assum.py <lemma>... : compile A_<lemma>.v = XCL_<lemma>.v + 'Print Assumptions <lemma>.' (parallel <=16), print the assumption report"""
import sys, os, json, subprocess, re
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.join(HERE, 'scratch', 'xcC')
man = json.load(open(os.path.join(d, 'xc_manifest.json')))
files = [f for f in man['files'] if f['lemma'] in sys.argv[1:]]


def one(f):
    t = open(os.path.join(d, f['file'])).read() + '\nPrint Assumptions %s.\n' % f['lemma']
    fn = os.path.join(d, 'A_%s.v' % f['lemma'])
    open(fn, 'w').write(t)
    qs = ['-Q', os.path.join(HERE, 'scratch', 'xc3'), 'X86Lib']
    for ns in sorted(set(ns for _, ns, _ in PK[f['pk']][1])):
        qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', f['pk'], ns), ns]
    r = subprocess.run(['timeout', '1500', ENV] + FL + qs + [fn], capture_output=True, text=True, cwd=d)
    return f['lemma'], r.returncode, (r.stdout + r.stderr)[-600:]


with ThreadPoolExecutor(16) as ex:
    for lem, rc, out in ex.map(one, files):
        print(lem, 'rc', rc, re.sub(r'\s+', ' ', out), flush=True)
