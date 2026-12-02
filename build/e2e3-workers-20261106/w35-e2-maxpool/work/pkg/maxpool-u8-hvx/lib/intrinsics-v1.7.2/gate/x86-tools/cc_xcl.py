#!/usr/bin/env python3
"""cc_xcl.py <xcdir> [pkg...] : compile every XCL_*.v of the given packages in parallel (32 jobs); print a status table."""
import sys, os, json, subprocess, re, collections
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.abspath(sys.argv[1])
want = sys.argv[2:]
man = json.load(open(os.path.join(d, 'xc_manifest.json')))
files = [f for f in man['files'] if not want or f['pk'] in want]


def one(f):
    nss = sorted(set(ns for _, ns, _ in PK[f['pk']][1]))
    qs = ['-Q', d, 'X86Lib']
    for ns in nss:
        qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', f['pk'], ns), ns]
    log = os.path.join(d, f['file'] + '.log')
    with open(log, 'w') as lg:
        try:
            r = subprocess.run([ENV] + FL + qs + [os.path.join(d, f['file'])], stdout=lg, stderr=subprocess.STDOUT, timeout=1500, cwd=d)
            rc = r.returncode
        except subprocess.TimeoutExpired:
            rc = 124
    return f, rc


res = []
with ThreadPoolExecutor(32) as ex:
    for f, rc in ex.map(one, files):
        res.append((f, rc))
ok = [f for f, rc in res if rc == 0]
bad = [(f, rc) for f, rc in res if rc]
print('compiled', len(res), 'ok', len(ok), 'failed', len(bad))
for f, rc in bad:
    log = open(os.path.join(d, f['file'] + '.log')).read()
    msg = re.sub(r'\s+', ' ', log[-200:])
    print('FAIL', f['lemma'], rc, msg)
