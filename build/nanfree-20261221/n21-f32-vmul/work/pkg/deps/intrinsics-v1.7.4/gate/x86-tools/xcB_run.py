#!/usr/bin/env python3
"""xcB_run.py <lemma>... : regenerate scratch/xcB, compile given lemmas (names without xc_ prefix ok), print status."""
import sys, os, json, subprocess, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.join(HERE, 'scratch', 'xcB')
subprocess.run([sys.executable, os.path.join(HERE, 'lib/x86/xcheck/xcheck_gen.py'), os.path.join(HERE, 'inventory.json'), d], capture_output=True)
man = json.load(open(os.path.join(d, 'xc_manifest.json')))
want = sys.argv[1:]
files = [f for f in man['files'] if any(f['lemma'] == w or f['lemma'] == 'xc_' + w for w in want)]
def one(f):
    nss = sorted(set(ns for _, ns, _ in PK[f['pk']][1]))
    qs = ['-Q', d, 'X86Lib']
    for ns in nss:
        qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', f['pk'], ns), ns]
    cmd = ['timeout', '-s', 'KILL', '1500', 'prlimit', '--as=34359738368', ENV] + FL + qs + [os.path.join(d, f['file'])]
    t0 = time.time()
    with open(os.path.join(d, f['file'] + '.log'), 'w') as lg:
        r = subprocess.run(cmd, stdout=lg, stderr=subprocess.STDOUT, cwd=d)
    return f, r.returncode, time.time() - t0
with ThreadPoolExecutor(12) as ex:
    for f, rc, dt in ex.map(one, files):
        print(f['lemma'], f['status'], 'rc=%d' % rc, '%.0fs' % dt)
        if rc:
            print(open(os.path.join(d, f['file'] + '.log')).read()[-1500:])
