#!/usr/bin/env python3
"""xc_run.py <xcdir> [--lib] [--timeout S] [--only SUBSTR]... [--files f1.v f2.v ...]
Compile the cross-check files of <xcdir> (written by lib/x86/xcheck/xcheck_gen.py: xc_manifest.json lists them).
  --lib   first compile X86Base.v X86Lib.v X86Range.v Xtac.v of <xcdir> in this order (namespace X86Lib -> <xcdir>)
Every coqc runs under `timeout` and `prlimit --as=34359738368` (32 GiB); 32 files in parallel.
Writes <xcdir>/status.json {file: rc} and prints failures.  rc=124: timeout."""
import sys, os, json, subprocess, re, time
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
args = sys.argv[1:]
d = os.path.abspath(args.pop(0))
lib = '--lib' in args
to = 900
only = []
files_arg = []
i = 0
while i < len(args):
    if args[i] == '--timeout': to = int(args[i + 1]); i += 2
    elif args[i] == '--only': only.append(args[i + 1]); i += 2
    elif args[i] == '--files':
        files_arg = args[i + 1:]; break
    else: i += 1


def run(qs, path, log, tmo):
    cmd = ['timeout', '-s', 'KILL', str(tmo), 'prlimit', '--as=34359738368', ENV] + FL + qs + [path]
    with open(log, 'w') as lg:
        r = subprocess.run(cmd, stdout=lg, stderr=subprocess.STDOUT, cwd=d)
    return r.returncode


if lib:
    import shutil
    for f, src in [('X86Base.v', 'lib/x86'), ('X86Lib.v', 'lib/x86'), ('X86Range.v', 'lib/x86'), ('Xtac.v', 'lib/x86/xcheck'), ('XFloat.v', 'lib/x86/xcheck'), ('XLane.v', 'lib/x86/xcheck')]:
        shutil.copy(os.path.join(HERE, src, f), os.path.join(d, f))
    for f in ['X86Base.v', 'X86Lib.v', 'X86Range.v', 'Xtac.v', 'XFloat.v', 'XLane.v']:
        t0 = time.time()
        rc = run(['-Q', d, 'X86Lib'], os.path.join(d, f), os.path.join(d, f + '.log'), 1800)
        print('lib', f, 'rc=%d' % rc, '%.0fs' % (time.time() - t0), flush=True)
        if rc: sys.exit(1)
man = json.load(open(os.path.join(d, 'xc_manifest.json')))
files = man['files']
if files_arg: files = [f for f in files if f['file'] in files_arg or f['lemma'] in files_arg]
if only: files = [f for f in files if any(o in f['file'] for o in only)]


def one(f):
    nss = sorted(set(ns for _, ns, _ in PK[f['pk']][1]))
    qs = ['-Q', d, 'X86Lib']
    for ns in nss:
        qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', f['pk'], ns), ns]
    t0 = time.time()
    rc = run(qs, os.path.join(d, f['file']), os.path.join(d, f['file'] + '.log'), to)
    return f, rc, time.time() - t0


stp = os.path.join(d, 'status.json')
st = json.load(open(stp)) if os.path.exists(stp) else {}
res = []
with ThreadPoolExecutor(32) as ex:
    for f, rc, dt in ex.map(one, files):
        st[f['file']] = rc
        res.append((f, rc, dt))
json.dump(st, open(stp, 'w'), indent=0)
bad = [(f, rc) for f, rc, _ in res if rc]
print('compiled', len(res), 'ok', len(res) - len(bad), 'failed', len(bad))
for f, rc in bad:
    log = open(os.path.join(d, f['file'] + '.log')).read()
    print('FAIL', f['lemma'], rc, re.sub(r'\s+', ' ', log[-160:]))
