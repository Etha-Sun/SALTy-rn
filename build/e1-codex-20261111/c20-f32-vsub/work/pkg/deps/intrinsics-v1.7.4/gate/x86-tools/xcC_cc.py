#!/usr/bin/env python3
"""xcC_cc.py <xcdir> <lemma>... : compile XCL_<lemma>.v (libs from scratch/xc3) in parallel (<=16); prints rc and time"""
import sys, os, json, subprocess, re, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.abspath(sys.argv[1])
man = json.load(open(os.path.join(d, 'xc_manifest.json')))
want = sys.argv[2:]
files = [f for f in man['files'] if f['lemma'] in want]


def one(f):
    nss = sorted(set(ns for _, ns, _ in PK[f['pk']][1]))
    qs = ['-Q', os.path.join(HERE, 'scratch', 'xc3'), 'X86Lib']
    for ns in nss:
        qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', f['pk'], ns), ns]
    log = os.path.join(d, f['file'] + '.log')
    t = time.time()
    with open(log, 'w') as lg:
        try:
            r = subprocess.run(['timeout', '1500', ENV] + FL + qs + [os.path.join(d, f['file'])], stdout=lg, stderr=subprocess.STDOUT, cwd=d)
            rc = r.returncode
        except Exception as e:
            rc = 999
    return f, rc, time.time() - t


with ThreadPoolExecutor(16) as ex:
    for f, rc, dt in ex.map(one, files):
        print(f['lemma'], 'rc', rc, '%.0fs' % dt, f['status'], flush=True)
        if rc:
            print(open(os.path.join(d, f['file'] + '.log')).read()[-1500:])
